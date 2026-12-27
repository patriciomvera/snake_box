import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 1026919682362613892) (lf 954846692342661144) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147913) (lf 113262583349326) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 639588116658765836) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110511187435657) (lf 13087014940) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485351) (lf 136352327729180) (lf 7449485351) (lf 7449485351)) (node (lf 53331750412361) (lf 1004393985764278284) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528305913909) (lf 90163711967268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898505) (lf 9297843639466133225488) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098977826827436180) (lf 9150404802561591132190) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 1004396186532397094) (lf 2023623) (lf 2023623)) (node (lf 2072701) (lf 936846584397054000) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 819738698689249304) (lf 1253401) (lf 1253401)) (node (lf 139101174472877) (lf 1116992774689718326) (lf 139101174472877) (lf 139101174472877)) (node (lf 1040479) (lf 140752454680632) (lf 1040479) (lf 1040479)) (node (lf 3522847) (lf 9445804936808404729936) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 1116979577059786780) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893214411) (lf 927851480844189768) (lf 13893214411) (lf 13893214411)) (node (lf 15772262573) (lf 1152998479011119116) (lf 15772262573) (lf 15772262573))) (node (node (lf 10403045515) (lf 107212987940894) (lf 10403045515) (lf 10403045515)) (node (lf 401449) (lf 1117005965339246620) (lf 401449) (lf 401449)) (node (lf 114912858284177) (lf 1004392886386851854) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641074869) (lf 7674692301558441803812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 79724123619464) (lf 6198817656675055681552) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161190) (lf 9298059819944828796958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 116009885630506) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747998) (lf 1044949469739221040) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10671579283) (lf 7526983234382605828120) (lf 10671579283) (lf 10671579283)) (node (lf 140750441922748) (lf 11543756896) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1153044114113036368) (lf 1892547) (lf 1892547)) (lf 3227955))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 100067101294620) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980293) (lf 1135023662786642004) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877774) (lf 1071934784022183950) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 95117487743109) (lf 136352529645688) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538930286643) (lf 7379454321087469649950) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762089264516544363790356) (lf 950352989795991572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 936839987327270950) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 900814493138354192) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819341491) (lf 1134993975838244894) (lf 12819341491) (lf 12819341491)) (node (lf 1827037) (lf 14965735472) (lf 1827037) (lf 1827037)) (node (lf 141304224751809) (lf 855787287454646328) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 999903581552459926) (lf 918828892184739864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 9150539922645040398388) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876133) (lf 7674485120582419595272) (lf 1876133) (lf 1876133)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 1135006070465789980) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 950357387037261832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395038999347280) (lf 7010609506107596963860) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 113810124972175) (lf 136352529055840) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661720085) (lf 94568604221470) (lf 33538661720085) (lf 33538661720085)) (node (lf 680007) (lf 1004396186398179364) (lf 680007) (lf 680007)) (node (lf 141303956283625) (lf 9445669805729839185958) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 954862087049461892) (lf 7527172381168909221904) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004373065121946) (lf 105564391342120) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6510321749) (lf 950373882530496562) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 8560226102284798001212) (lf 3195149) (lf 3195149))) (node (node (lf 352291) (lf 918839887301017624) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 927841585239539766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 846751500763332616) (lf 1908841) (lf 1908841)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1116976278928293912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 116561118232660) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 6124985642184786214924) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 878294296917508126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228210727) (lf 954873077803057180) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412305) (lf 122604942131212) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434528969722038816768052) (lf 1071946878650023972) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 26939175837705) (lf 94567663894544) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 918839887703670814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 116009617260582) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619388) (lf 127550328602672) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3825410057) (lf 927825091356753944) (lf 3825410057) (lf 3825410057)) (node (lf 4228309023) (lf 12886311008) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 1044951124644003900) (lf 6510288977) (lf 6510288977)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 810740295393411100) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 109959619280968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980222125) (lf 9003056020057410568204) (lf 16980222125) (lf 16980222125))) (node (node (lf 13624500363) (lf 107215270084660) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158069854242) (lf 1117009263874179100) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 114912791167120) (lf 1004396184921784334) (lf 114912791167120) (lf 114912791167120)) (node (lf 9298276040563618513108) (lf 8560226089090658467876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114358941237384) (lf 864777999537651728) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772813353) (lf 9150503881753393463326) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711884953) (lf 122606955462698) (lf 16711884953) (lf 16711884953)) (node (lf 115457101795695841518534718) (lf 1153049056546455600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 9150296712871999160344) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 900825490670551092) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 1153049062921994344) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 107215269789712) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 113261241024540) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432133) (lf 1135043453995942008) (lf 14027432133) (lf 14027432133)) (node (lf 16040902862) (lf 6936714443421567451156) (lf 16040902862) (lf 16040902862))) (node (node (lf 918813498284261508) (lf 927851487487967304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834789) (lf 9150341752166807830558) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206549) (lf 116008409301012) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 846767993437749286) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980840616371656237060) (lf 810727104206766096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12685041819) (lf 1134993975972691998) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 116011630624816) (lf 1810587) (lf 1810587)) (node (lf 17249009856) (lf 1153024867290284088) (lf 17249009856) (lf 17249009856))) (node (node (lf 2080612377) (lf 1116987275789402136) (lf 2080612377) (lf 2080612377)) (node (lf 7822338331541218279556) (lf 1116991672091082804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9445471630853560107016) (lf 1892455) (lf 1892455)) (lf 3457353))) (node (node (node (lf 79791760605869320014209028) (lf 107212585287704) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611234445) (lf 918834384642424860) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967695) (lf 950363984107126792) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657395038596497456) (lf 8781505944386189901844) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 7600770206283894702214) (lf 138551552360572) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995749) (lf 7600869293167915466782) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038938879508502) (lf 122606552809508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153058410315284712) (lf 1153014971685535786) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3691192343) (lf 927820694518611984) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810909) (lf 900812290893873192) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820749) (lf 1153037515030003762) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 9445777904215524180028) (lf 3195157) (lf 3195157))) (node (node (lf 10773348921001831055364) (lf 1116998270905679896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 40136939708425) (lf 100064014630966) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 7674692286165279014920) (lf 7047028777) (lf 7047028777)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 810734797835190300) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443769540) (lf 136352327729248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925323) (lf 6936714439023520940044) (lf 1925323) (lf 1925323))) (node (node (lf 7379454317793767399556) (lf 107215269904414) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7449436175) (lf 109959619084316) (lf 7449436175) (lf 7449436175)) (node (lf 6510223437) (lf 950367282910494732) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576213) (lf 8781451909986754379812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398541) (lf 900799095143366672) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 1116998271308333086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 950367284655325222) (lf 5973385241) (lf 5973385241)) (node (lf 141304224768245) (lf 1044938474622779440) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 84122707067016) (lf 1134990677302804504) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575607) (lf 109962706288712) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 1098994320172548156) (lf 942187) (lf 942187)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 918826688060915740) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 1135019264605683788) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554170245292) (lf 6936723447322287325198) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 9887580933094851559428) (lf 107215270101046) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 138546787385372) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745107) (lf 122605076414478) (lf 1745107) (lf 1745107)) (node (lf 9298262528114529304756) (lf 9445777891021384646692) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422773267) (lf 7822131135164449013776) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136297) (lf 9150512888952648220702) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 950373881993625642) (lf 761883) (lf 761883)) (node (lf 70927023841377) (lf 1071954575231483954) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4093878285) (lf 6641584554839210524696) (lf 4093878285) (lf 4093878285)) (node (lf 1613893) (lf 105565196648500) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1153055659991761012) (lf 7852564517) (lf 7852564517)) (lf 3277113))) (node (node (node (lf 10134610055) (lf 107212584484888) (lf 10134610055) (lf 10134610055)) (node (lf 1044928033423917192) (lf 138550008840220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832738501) (lf 950340894362599432) (lf 14832738501) (lf 14832738501)) (node (lf 7449944113) (lf 6936741465019331723284) (lf 7449944113) (lf 7449944113))) (node (node (lf 43432789811215) (lf 927853686511222860) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 105564660285470) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 1044951121959649300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950943320) (lf 7010609516003201613862) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516071190661) (lf 900825488254631952) (lf 99516071190661) (lf 99516071190661)) (node (lf 16845889715) (lf 864790095776350248) (lf 16845889715) (lf 16845889715)) (node (lf 1728715) (lf 130856044576816) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 1071971067906097208) (lf 3285391) (lf 3285391))) (node (node (lf 6509813785) (lf 7379508360984463310872) (lf 6509813785) (lf 6509813785)) (node (lf 1630279) (lf 927847088569040950) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 7674593206973476683784) (lf 16577798375) (lf 16577798375)) (lf 3457357))) (node (node (node (lf 92919001325703) (lf 13087637532) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 1116992771199516700) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297862) (lf 1044957718224109576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 9445831925420820168724) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394254614662) (lf 6641512492847125954576) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 9297969747952281223198) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 950373881590972452) (lf 2023641) (lf 2023641)) (node (lf 1153058410180968664) (lf 8781496949281563050026) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10268893319) (lf 1134986279256850448) (lf 10268893319) (lf 10268893319)) (node (lf 12953559221) (lf 9150539916047970631720) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 116012436029496) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 9445669818923978719294) (lf 3424537) (lf 3424537))) (node (node (lf 95119098552453) (lf 900803494800850968) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 109964048465992) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 7674728314962298044424) (lf 128108608430249) (lf 128108608430249)) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999046) (lf 918821190502694940) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769480) (lf 136352327778424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 6936723446222775697420) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661961230) (lf 1135019264605519900) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5436416017) (lf 1098994316951322636) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 1044925280483213348) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 79171279880208) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 7600959365160463040542) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901705) (lf 1071979318001647654) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719037) (lf 1071961172301299760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118757524684936) (lf 6641539518842936737816) (lf 118757524684936) (lf 118757524684936)) (node (lf 105565935550622) (lf 116559776055380) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990885) (lf 1153044113307729988) (lf 1990885) (lf 1990885)) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1116985074618007580) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249052440094493458444) (lf 113258154164302) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8523735119) (lf 846754799298150414) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797112474236461060) (lf 112163273834572) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16308953267) (lf 774711505487986718) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1071972719321268238) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 9445498668943998795814) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 711647914417700880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 9150539910550412492830) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007691) (lf 1098994318964588586) (lf 1007691) (lf 1007691)) (node (lf 8658067577) (lf 9002857882564526833714) (lf 8658067577) (lf 8658067577))) (node (node (lf 4228112399) (lf 9150341748868272947224) (lf 4228112399) (lf 4228112399)) (node (lf 97926681115943859833552900) (lf 900818887963639860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 6936606350433440595976) (lf 15638241477) (lf 15638241477)) (lf 3309885))) (node (node (node (lf 13356032135) (lf 107215269855256) (lf 13356032135) (lf 13356032135)) (node (lf 1342130965958639626) (lf 900818886352863260) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8117504253868195217548) (lf 950352988990685192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8657903697) (lf 936830091722620948) (lf 8657903697) (lf 8657903697))) (node (node (lf 87420906365067) (lf 113262784675918) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524332597) (lf 954857689606422558) (lf 64325524332597) (lf 64325524332597)) (node (lf 778329) (lf 1153044110086504468) (lf 778329) (lf 778329)) (node (lf 113643749955258445145505848) (lf 9445579733737291612198) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810731505810817156) (lf 105562780729360) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16845791403) (lf 819747499614322728) (lf 16845791403) (lf 16845791403)) (node (lf 1663131) (lf 140752454680624) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 1153055653616320568) (lf 3211529) (lf 3211529))) (node (node (lf 6509797393) (lf 819738701508034584) (lf 6509797393) (lf 6509797393)) (node (lf 13490512007) (lf 1135012671428460598) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 846751500763267080) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 110510650499205) (lf 109964249595932) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288686607) (lf 112163071557660) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092016033906830) (lf 1004380791624548364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 7600743184681767469072) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 7527091324072197799966) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1071979317867429924) (lf 1728663) (lf 1728663)) (node (lf 16980599019) (lf 9445804915917683802154) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546503) (lf 711652306021744664) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 105565197271092) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 130856044576824) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 9445777908613570691140) (lf 3408159) (lf 3408159))) (node (node (lf 99517413499013) (lf 927825092565123096) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 954875284074168396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 9445777875628221857800) (lf 136904835670185) (lf 136904835670185)) (lf 3375457))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 1026919682631049348) (lf 1116976278525444120) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035269) (lf 1117005970171428942) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129196200) (lf 6936615359831718608908) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 110512261177481) (lf 136352529055772) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228259855) (lf 138551351017500) (lf 4228259855) (lf 4228259855)) (node (lf 5436465225) (lf 950352989259120652) (lf 5436465225) (lf 5436465225)) (node (lf 68727329300565) (lf 846766893926055972) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3288473615) (lf 684626316653428752) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675319459988) (lf 9297978755151535980574) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1630359) (lf 116009617195046) (lf 1630359) (lf 1630359)) (node (lf 68727732084797) (lf 1153019369732063280) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677893641) (lf 105563317043224) (lf 1677893641) (lf 1677893641)) (node (lf 139100905971885) (lf 109964049088584) (lf 139100905971885) (lf 139100905971885)) (node (lf 778271) (lf 950363987596787772) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 9445831958406169002064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1134993975837704220) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 954873078608461896) (lf 15772262603) (lf 15772262603)) (node (lf 16980418765) (lf 936825693676175372) (lf 16980418765) (lf 16980418765))) (node (node (lf 11476787339) (lf 107213658783784) (lf 11476787339) (lf 11476787339)) (node (lf 401425) (lf 1135020364117164060) (lf 401425) (lf 401425)) (node (lf 114912724066449) (lf 950350790370050062) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 8560136017098110894116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936828446616682632) (lf 774706006990241808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 900806795349000222) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 122606955397162) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 1098992666072973360) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579275) (lf 7600770210677578252312) (lf 10671579275) (lf 10671579275)) (node (lf 140750441922748) (lf 138550008856700) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1071984268823871592) (lf 1990891) (lf 1990891)) (lf 3277107))) (node (node (node (lf 7231862348606289805445) (lf 878285499884830736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 12886310940) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 1135043453861691488) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935654) (lf 7674692289463813898254) (lf 16040935654) (lf 16040935654))) (node (node (lf 112709673787525) (lf 138551552901244) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 7527028273677414498334) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 116008409235476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 1044926379994775590) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 927836090902626320) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819341483) (lf 86869875097630) (lf 12819341483) (lf 12819341483)) (node (lf 1810643) (lf 116011093688368) (lf 1810643) (lf 1810643)) (node (lf 17249042680) (lf 1044938474622779448) (lf 17249042680) (lf 17249042680))) (node (node (lf 999903581552459918) (lf 927836091439497240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 1116991671688233012) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 107212585041944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 98964502642716) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 116007603994632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395038999347248) (lf 8781496937186935144468) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 113810124955787) (lf 138551552344160) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299813) (lf 6715425577628246376478) (lf 64325524299813) (lf 64325524299813)) (node (lf 974919) (lf 122606552743972) (lf 974919) (lf 974919)) (node (lf 141303956283609) (lf 9445804913718660546598) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 954862087250813060) (lf 900799096754339856) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126003272882405530) (lf 1116998271979421736) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321741) (lf 1044951123972915250) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 8781587031169715273788) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 927847086555775000) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 954863183003811894) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 936823494652919816) (lf 7047274537) (lf 7047274537)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 1134990677437808664) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 1117009268706312276) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 666609713886167052) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379454313395251101828) (lf 107213927727134) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2886000655) (lf 109957605818396) (lf 2886000655) (lf 2886000655)) (node (lf 5436465169) (lf 116007872430092) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 1153011673150652452) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 810727101253779472) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930791) (lf 927847086958428190) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 122606687027238) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672658288700) (lf 130849266139184) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252196339615170568) (lf 954846689523630104) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8523341879) (lf 136352328155256) (lf 8523341879) (lf 8523341879)) (node (lf 106390194929471084095537232) (lf 1044957721713770556) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 819747494782369820) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 927853679867445324) (lf 1679437) (lf 1679437)) (node (lf 138554170441932) (lf 9445777877827245113356) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 7453250302387237781643) (lf 954870335466537012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 1135023662652096540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912656949392) (lf 122605076348942) (lf 114912656949392) (lf 114912656949392)) (node (lf 9298276040563618513076) (lf 9002947946860493013028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 114358941221000) (lf 7379409277394614468624) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772813337) (lf 918821193858514974) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 950362886877184042) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 1153052355081388080) (lf 2105473) (lf 2105473))) (node (node (lf 4093878299) (lf 9297870665461944008728) (lf 4093878299) (lf 4093878299)) (node (lf 1614019) (lf 918839889180065844) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1099009165123027054) (lf 7047258181) (lf 7047258181)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 79171279937552) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 116559775957020) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 14160748592) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877774) (lf 9445471637450629873684) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 918828891447050372) (lf 954873085252239432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661834773) (lf 756691607272882206) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470204565) (lf 950362885400789012) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122617) (lf 936839987327336486) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 99516071190675) (lf 864791193677381648) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845873331) (lf 105564660367400) (lf 16845873331) (lf 16845873331)) (node (lf 1827019) (lf 116012436029488) (lf 1827019) (lf 1827019)) (node (lf 141304157634752) (lf 1071961172301299768) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 2080612369) (lf 1135001674298916888) (lf 2080612369) (lf 2080612369)) (node (lf 8412634141899923931268) (lf 1135006070600597556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 747672308155727880) (lf 7986864231) (lf 7986864231)) (lf 3375437))) (node (node (node (lf 84122371432583) (lf 107212987154460) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460010125) (lf 927841584031383580) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 950373879711924232) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 9445669795834234535956) (lf 1990771) (lf 1990771))) (node (node (lf 927820697673220230) (lf 684626310076760080) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702859460787) (lf 7822230222052832739358) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777875) (lf 950362886474530852) (lf 1777875) (lf 1777875)) (node (lf 1153058410315284696) (lf 9445534699940041080874) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3691241495) (lf 927820696531877904) (lf 3691241495) (lf 3691241495)) (node (lf 173726931255324) (lf 918826689403387944) (lf 173726931255324) (lf 173726931255324)) (node (lf 8389369941) (lf 1153044112099770418) (lf 8389369941) (lf 8389369941)) (node (lf 3227925) (lf 9445804925813288452156) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414891845003001860) (lf 1135012669415194648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 918844288031883336) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 8560136001704948105224) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 100066833784966) (lf 819741997224149020) (lf 100066833784966) (lf 100066833784966)) (node (lf 7969930299079227113608) (lf 138551351017568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925291) (lf 8560027917512914272268) (lf 1925291) (lf 1925291))) (node (node (lf 1006739467) (lf 900827138461597726) (lf 1006739467) (lf 1006739467)) (node (lf 7449600039) (lf 954875276826345500) (lf 7449600039) (lf 7449600039)) (node (lf 5436448785) (lf 1044951121422778380) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 9002812838871671652388) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3288473609) (lf 918813493921284112) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407757334) (lf 1135012669817847838) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 1004417077253636134) (lf 6510288969) (lf 6510288969)) (node (lf 17249050875) (lf 1071960072789655600) (lf 17249050875) (lf 17249050875))) (node (node (lf 972861642219094152) (lf 83571339657240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 1117002670294368328) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1153037515701092412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 927833887449874460) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249052440094493458500) (lf 112158642536524) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 138553767592108) (lf 8781397854696597929998) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 9887797105876965343236) (lf 918841538581725238) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 8456503324) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 950362884998135822) (lf 1728707) (lf 1728707)) (node (lf 9298276040562678857908) (lf 9445804912619148918820) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10134659219) (lf 711647912404434960) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 9298086841542593069086) (lf 66524279136281) (lf 66524279136281)) (node (lf 680011) (lf 1044951123436044330) (lf 680011) (lf 680011)) (node (lf 8658083961) (lf 1098976173398360114) (lf 8658083961) (lf 8658083961))) (node (node (lf 33537050976269) (lf 864783497632743448) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412161093) (lf 1116998272784728116) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 5239505895649074839560) (lf 6778560549) (lf 6778560549)) (lf 3178813))) (node (node (node (lf 11208351879) (lf 878288798956634136) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580040) (lf 11543756828) (lf 127554691580040) (lf 127554691580040)) (node (lf 121509793800333) (lf 1004392885984198664) (lf 121509793800333) (lf 121509793800333)) (node (lf 8657952849) (lf 801722100888240148) (lf 8657952849) (lf 8657952849))) (node (node (lf 5301739535) (lf 112163273048140) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 900814494077878302) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 1071972719723921428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950943288) (lf 7674692302657953431590) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117108257235077) (lf 918839886764146704) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819194011) (lf 810740298346299432) (lf 12819194011) (lf 12819194011)) (node (lf 2056403) (lf 130856849883184) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 1153035862406725688) (lf 3514795) (lf 3514795))) (node (node (lf 6509813777) (lf 810731502253277208) (lf 6509813777) (lf 6509813777)) (node (lf 5302198343) (lf 954868686333313078) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 8560036922513145774088) (lf 15638257863) (lf 15638257863)) (lf 3490125))) (node (node (node (lf 110511187370119) (lf 107214463729692) (lf 110511187370119) (lf 110511187370119)) (node (lf 846771849111306380) (lf 1135007169977434140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8191291231262545068174) (lf 1071972718918615048) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 747687701318516772) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 810734802801426462) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777815) (lf 1044951123033391140) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 9445579735936314867754) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 79173293703184) (lf 12282175639) (lf 12282175639)) (node (lf 12953559213) (lf 1116985074618466344) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 122609505796152) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 9445804926912800079934) (lf 3522841) (lf 3522841))) (node (node (lf 125905692598437) (lf 7822338305145354944536) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 1117002671636545608) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 8781587002582412951560) (lf 136904835899593) (lf 136904835899593)) (lf 3391835)))) (node (node (node (node (lf 873778601320824964) (lf 3375481) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 126456052375686) (lf 927828389891653660) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560262142083443753096) (lf 138551351033980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 76969572433932) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 107212987695134) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567661928462) (lf 112158642372636) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6510223377) (lf 1153037512479866892) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028021) (lf 1071946878650089508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 1116971880478375952) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642742935) (lf 7822320294045380313118) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 1098994318696153126) (lf 5973286937) (lf 5973286937)) (node (lf 17249050813) (lf 1153025966801928240) (lf 17249050813) (lf 17249050813))) (node (node (lf 118757524668552) (lf 6715326495137909162008) (lf 118757524668552) (lf 118757524668552)) (node (lf 141300197744829) (lf 1117009267364134996) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876163) (lf 1044951125986181200) (lf 1876163) (lf 1876163)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 1134999473395925020) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052440094493409292) (lf 1117009263874277460) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1040495) (lf 936826793187737614) (lf 1040495) (lf 1040495))) (node (node (lf 95117487743115) (lf 113262785462350) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 6641584558137745408030) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1071979316391034894) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 91263223595046) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 864783497095872528) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 9298113863140357341214) (lf 66524279021593) (lf 66524279021593)) (node (lf 614427) (lf 1153044111562899498) (lf 614427) (lf 614427)) (node (lf 70926889590881) (lf 9445777898717966041138) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 86441664369572064459407374) (lf 819749700382408728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 918833286473154612) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 7674476113383164837896) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 1122313) (lf 900827138058944536) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 954862082686615580) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 1004396184519131144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657903665) (lf 9445534687845413175316) (lf 8657903665) (lf 8657903665))) (node (node (lf 113809185431691) (lf 116561319559252) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638464533) (lf 94568603975710) (lf 31339638464533) (lf 31339638464533)) (node (lf 729159) (lf 950350791846445092) (lf 729159) (lf 729159)) (node (lf 113643749955257345633878072) (lf 8560145025396877279270) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 954846693886673028) (lf 1116998270368808976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295240175770) (lf 900825489865244712) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056347) (lf 116010422566962) (lf 2056347) (lf 2056347)) (node (lf 3227913) (lf 8781505966376422457404) (lf 3227913) (lf 3227913))) (node (node (lf 6509764625) (lf 9150404799263056248856) (lf 6509764625) (lf 6509764625)) (node (lf 15503843527) (lf 105565331111990) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 936823494652854280) (lf 16577781927) (lf 16577781927)) (lf 3490127))) (node (node (node (lf 92919001325701) (lf 112163272884252) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449485355) (lf 113262583201820) (lf 7449485355) (lf 7449485355)) (node (lf 1712209) (lf 950340894631034892) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 7822104113566684741648) (lf 44531361898509) (lf 44531361898509)) (node (lf 846776247694688404) (lf 7600878300367170224158) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827015) (lf 1153037514090479652) (lf 1827015) (lf 1827015)) (node (lf 2072827) (lf 9445831937515448074282) (lf 2072827) (lf 2072827))) (node (node (lf 12282224791) (lf 756688302966538264) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 98967590010932) (lf 16980091053) (lf 16980091053)) (node (lf 138553297895628) (lf 130856849883192) (lf 138553297895628) (lf 138553297895628)) (node (lf 3440927) (lf 9445804930211334963268) (lf 3440927) (lf 3440927))) (node (node (lf 125906229502117) (lf 954846690329395224) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 112163071721548) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 9445804897225986129928) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408225))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1134990677303361560) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1135020368680943694) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020815994978472) (lf 7674485122781442850828) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 110512261243017) (lf 138551552344092) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600049) (lf 12885934108) (lf 7449600049) (lf 7449600049)) (node (lf 44535523123217) (lf 1004396184787566604) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329169461) (lf 936838887815643172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398543) (lf 711647907975233552) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 819742002056183838) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 122606686961702) (lf 2023575) (lf 2023575)) (node (lf 68727329235005) (lf 103358120001584) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410069) (lf 900803493189877784) (lf 3825410069) (lf 3825410069)) (node (lf 1135012671898681516) (lf 113262583971918) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827023) (lf 950367286131720252) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 9445804950002544263272) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 86869874556956) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 1117002666804510792) (lf 13758980235) (lf 13758980235)) (node (lf 16980418733) (lf 7674692288364302270476) (lf 16980418733) (lf 16980418733))) (node (node (lf 13624270987) (lf 13087801516) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 113258154016796) (lf 3288670225) (lf 3288670225)) (node (lf 114912791199944) (lf 1004393985898496014) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104664330421) (lf 8781496945983028166692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936828446616682632) (lf 6641539514444890226704) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 7822338308443889827870) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885001) (lf 950357389318963242) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 1153035862406725680) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302683) (lf 7822131139562495524888) (lf 1302683) (lf 1302683)) (node (lf 17181450430) (lf 864791196093300788) (lf 17181450430) (lf 17181450430)) (node (lf 1925315) (lf 1071984269629177960) (lf 1925315) (lf 1925315)) (lf 3309875))) (node (node (node (lf 1105927) (lf 107212047613968) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 109962706092060) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 136347898544224) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 8781496933888400261134) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112711552868493) (lf 13087801470) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579221) (lf 7600815249972386922526) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974708232082422267924) (lf 122605479002132) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1117028513516142774) (lf 1071947978161651750) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 46732801187861) (lf 94567664451600) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819341467) (lf 9298275992726942973982) (lf 12819341467) (lf 12819341467)) (node (lf 1810635) (lf 122608163455024) (lf 1810635) (lf 1810635)) (node (lf 141304157634752) (lf 1071960072789655608) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 999903581552427150) (lf 954857689203769368) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747289221) (lf 1135006070466150452) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 6936714436824497684488) (lf 16443547813) (lf 16443547813)) (lf 3408201))) (node (node (node (lf 79791760605864921497911300) (lf 1116999920173121560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 105565330522140) (lf 11611234469) (lf 11611234469)) (node (lf 131405666967755) (lf 122604673761288) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657395038999150640) (lf 9002857866071852417044) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 113810124955783) (lf 13087260768) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325524299797) (lf 864790095105261598) (lf 64325524299797) (lf 64325524299797)) (node (lf 581655) (lf 950357388916310052) (lf 581655) (lf 581655)) (node (lf 136905641238745) (lf 9445831935316424818726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237015) (lf 7600977371862391160848) (lf 1237015) (lf 1237015)) (node (lf 1126004372394033306) (lf 1135012670488936488) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389402717) (lf 1071972721737187378) (lf 8389402717) (lf 8389402717)) (node (lf 3260685) (lf 9445669817824467091516) (lf 3260685) (lf 3260685))) (node (node (lf 10773132748219717271556) (lf 954868684320047128) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535120453701) (lf 1116992771199860790) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032777) (lf 1044909887320424456) (lf 8121032777) (lf 8121032777)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 756691601501437980) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668971721) (lf 1135023667215827028) (lf 128107668971721) (lf 128107668971721)) (node (lf 1958123) (lf 8559955859918876213260) (lf 1958123) (lf 1958123))) (node (node (lf 7379454317793297612932) (lf 878300893987373086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449436199) (lf 1117002666804314140) (lf 7449436199) (lf 7449436199)) (node (lf 53331750395977) (lf 950362884863918092) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320661) (lf 801730897383931940) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3288473613) (lf 819734300642738192) (lf 3288473613) (lf 3288473613)) (node (lf 93694038668630720082395158) (lf 954868684722700318) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 950362886608748582) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227422780) (lf 140746078748720) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84122774184073) (lf 83569326391320) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672799) (lf 12886311038) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 1071972722408276028) (lf 876645) (lf 876645)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 105564390883356) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 954875277631717452) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554170441900) (lf 9445804899425009385484) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1155085) (lf 107214464090164) (lf 1155085) (lf 1155085)) (node (lf 11289920812058490978322) (lf 116556688949276) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728595) (lf 950357387439915022) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 9445669804630327558180) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3422724115) (lf 7526983229984559317008) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 7822347315643144585246) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 950363986388828202) (lf 761931) (lf 761931)) (node (lf 70927023841401) (lf 1153055653616320560) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1946329101) (lf 711652312464211992) (lf 1946329101) (lf 1946329101)) (node (lf 1630403) (lf 927847088434823220) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1153052361456877678) (lf 7047258149) (lf 7047258149)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 79171280199696) (lf 11208302727) (lf 11208302727)) (node (lf 92919873962120) (lf 11543511068) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832771277) (lf 1004379691844468744) (lf 14832771277) (lf 14832771277)) (node (lf 8657952873) (lf 6936723450620822208532) (lf 8657952873) (lf 8657952873))) (node (node (lf 1171471) (lf 109964249792584) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 810742501530304542) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406084) (lf 950363984912433172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 1044926379994841126) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108257235091) (lf 819734303461523472) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259563) (lf 94569275064360) (lf 12819259563) (lf 12819259563)) (node (lf 2056415) (lf 122609505796144) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 1153025966801928248) (lf 3227907) (lf 3227907))) (node (node (lf 6509813789) (lf 94568201568280) (lf 6509813789) (lf 6509813789)) (node (lf 8412670170696942895236) (lf 900825490804768822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 747672308692598792) (lf 7449927751) (lf 7449927751)) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 107213658325020) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 954863182198259740) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 1004417075240370184) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 9445777882225291624468) (lf 7852679219) (lf 7852679219))) (node (node (lf 927828394321764490) (lf 5829855753602429288464) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 99517816152213) (lf 810734800788160542) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 1004406082002976804) (lf 1827033) (lf 1827033)) (node (lf 1121531563521933528) (lf 1153014971685601322) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893331) (lf 954842292282884112) (lf 10268893331) (lf 10268893331)) (node (lf 173731159187508) (lf 927833890671411240) (lf 173731159187508) (lf 173731159187508)) (node (lf 6241820701) (lf 116011093688376) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 9445615775728450175038) (lf 3277077) (lf 3277077))) (node (node (lf 10773348927598900822020) (lf 105563317846040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 927851487286640712) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 7674701293364533772296) (lf 136904835915977) (lf 136904835915977)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (node (lf 126456052383911) (lf 105563719712796) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560226109437932765320) (lf 12885934176) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 747674507178983436) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 918841536971112478) (lf 2885787659) (lf 2885787659)) (node (lf 7449403407) (lf 112156629106716) (lf 7449403407) (lf 7449403407)) (node (lf 6510223433) (lf 1071972719187050508) (lf 6510223433) (lf 6510223433)) (node (lf 134706483601589) (lf 9445534696641506197540) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5435957257) (lf 927820693310242832) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730988573316399126) (lf 105563720499230) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967257) (lf 1044951123167608870) (lf 8120967257) (lf 8120967257)) (node (lf 16980599029) (lf 1153024867290284080) (lf 16980599029) (lf 16980599029))) (node (node (lf 118757524684948) (lf 6198817661073102192664) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115691372703) (lf 112161729544268) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 1153044112770859068) (lf 1892581) (lf 1892581)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 954855485616750620) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344237589254090412032012) (lf 954876377143345230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 6936741461720796839950) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474236461066) (lf 107214598307894) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16308936883) (lf 136347898544156) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 950363984509779982) (lf 1990867) (lf 1990867)) (node (lf 8523817079) (lf 9445831934216913190948) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 9150296708473952649232) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 927828393113272350) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007699) (lf 1071972721200316458) (lf 1007699) (lf 1007699)) (node (lf 70927023808609) (lf 1153019369732112434) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 85837127663780156267462668) (lf 7822176175558769311768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 1135012671294242868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908965) (lf 630578717843881992) (lf 1908965) (lf 1908965)) (lf 3244349))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 127554691563656) (lf 819754091852234780) (lf 127554691563656) (lf 127554691563656)) (node (lf 13758931085) (lf 950350789967396872) (lf 13758931085) (lf 13758931085)) (node (lf 8657952817) (lf 81367618945044) (lf 8657952817) (lf 8657952817))) (node (node (lf 2080497675) (lf 1135019269370642508) (lf 2080497675) (lf 2080497675)) (node (lf 33538930286629) (lf 918828892587393054) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002017000365523092) (lf 1098994317488193556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950812216) (lf 8560136018197622521894) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136316053) (lf 927847086018904080) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845889707) (lf 864791195287994408) (lf 16845889707) (lf 16845889707)) (node (lf 1728667) (lf 134154579509296) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1153049056546455608) (lf 3547567) (lf 3547567))) (node (node (lf 1946361873) (lf 864791194214252568) (lf 1946361873) (lf 1946361873)) (node (lf 13893181639) (lf 105565330866230) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 7674611221371986198536) (lf 15638257831) (lf 15638257831)) (lf 3359055))) (node (node (node (lf 84122371432581) (lf 107214597963804) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288686631) (lf 100064014286876) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092566125297806) (lf 1153037512211431432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 747687701855387684) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 864774701002719248) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460773) (lf 864791194616905758) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728711) (lf 1044957720103157796) (lf 1728711) (lf 1728711)) (node (lf 8523849851) (lf 9445588743135569625130) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546515) (lf 1116971880881782800) (lf 10671546515) (lf 10671546515)) (node (lf 16980123837) (lf 1134999473396383784) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 127557509644344) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 9445831948510564352062) (lf 3391773) (lf 3391773))) (node (node (lf 99517145063557) (lf 918817893310365720) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 1135017070146060360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835899561) (lf 9002947931467330224136) (lf 136904835899561) (lf 136904835899561)) (lf 3440987)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 954849988058529820) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7600977402648716738632) (lf 1663051) (lf 1663051)) (node (lf 16980467917) (lf 846753699786522636) (lf 16980467917) (lf 16980467917))) (node (node (lf 11476770955) (lf 1116999920575774750) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567259275278) (lf 954876376337989660) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 114912858317001) (lf 1153044109549633548) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905641205973) (lf 1098968476816965668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059465) (lf 1134986279256293392) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 900806793335734302) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 1153037514224697382) (lf 8120901657) (lf 8120901657)) (node (lf 16980549821) (lf 936856480001851440) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269787) (lf 864778000074522648) (lf 1269787) (lf 1269787)) (node (lf 12953567420) (lf 136350985551968) (lf 12953567420) (lf 12953567420)) (node (lf 1925351) (lf 1071979320820219984) (lf 1925351) (lf 1925351)) (lf 3522863))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 92367432777756) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724082885) (lf 1135023662652194900) (lf 114912724082885) (lf 114912724082885)) (node (lf 909391) (lf 8781451897892126474254) (lf 909391) (lf 909391))) (node (node (lf 112709673787531) (lf 116561320345684) (lf 112709673787531) (lf 112709673787531)) (node (lf 1089971177462849682) (lf 6715371534432717832222) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135043605) (lf 950349691261059092) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 846767993437683750) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 756683908678221840) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511025036863824265240) (lf 954849990877544478) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007643) (lf 116010422517808) (lf 1007643) (lf 1007643)) (node (lf 8658067553) (lf 9445804920315730313266) (lf 8658067553) (lf 8658067553))) (node (node (lf 105014032031887) (lf 105564660236312) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 927840485727911988) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 639585917098639368) (lf 2007269) (lf 2007269)) (lf 3547567))) (node (node (node (lf 40134925950981) (lf 918841536568459288) (lf 40134925950981) (lf 40134925950981)) (node (lf 15772000427) (lf 98962489376796) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 116007603929096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7047094321) (lf 846758097833099284) (lf 7047094321) (lf 7047094321))) (node (node (lf 87420906365063) (lf 1117009268907638868) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 1116987276192055326) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 1004393987374891044) (lf 974937) (lf 974937)) (node (lf 136905775554793) (lf 9445588740936546369574) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954862087250813074) (lf 1135012668878323728) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004373065187498) (lf 927847087629516840) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9224371956932425629850) (lf 950362887414054962) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 9445588753031174275132) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 819738703521300504) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 900819987475267638) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1044909887320358920) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 110511187370117) (lf 113262784528412) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228259879) (lf 116561118134300) (lf 4228259879) (lf 4228259879)) (node (lf 53331750412365) (lf 1004392886252634124) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867093) (lf 9445480653445977653284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973577) (lf 684626314640162832) (lf 1140973577) (lf 1140973577)) (node (lf 1098981675319574692) (lf 7822239229252087496734) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023647) (lf 1153044111160246308) (lf 2023647) (lf 2023647)) (node (lf 2056435) (lf 97860293378096) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 94568200765464) (lf 12282159239) (lf 12282159239)) (node (lf 106115557138605) (lf 105565331488822) (lf 106115557138605) (lf 106115557138605)) (node (lf 794719) (lf 134154579509304) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 9003056057440805912656) (lf 3473695) (lf 3473695))) (node (node (lf 1026919682631073957) (lf 9150539907251877609496) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 110514274869385) (lf 112163071967308) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425576) (lf 9445831918823750402056) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 3691323431) (lf 83571340214296) (lf 3691323431) (lf 3691323431)) (node (lf 128107668906181) (lf 113262583595086) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 6198790635083801870468) (lf 13087260700) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449485327) (lf 927851479636181020) (lf 7449485327) (lf 7449485327)) (node (lf 6510223439) (lf 116007872364556) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389300) (lf 1044925280483147812) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140957193) (lf 756683904920027152) (lf 1140957193) (lf 1140957193)) (node (lf 34638441930803) (lf 900825489194156062) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 950357389050527782) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020102025499227619420) (lf 114354578456624) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 31337759285257) (lf 918817891967795224) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 116561118855252) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 950373883201585212) (lf 1826975) (lf 1826975)) (node (lf 3227941) (lf 9445831974898843418734) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 94569274605596) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 1135017065582428232) (lf 13893197963) (lf 13893197963)) (node (lf 15369609389) (lf 9445669791436188024844) (lf 15369609389) (lf 15369609389))) (node (node (lf 11476885643) (lf 13087637600) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 116554675683356) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 950352989393338382) (lf 114912791199888) (lf 114912791199888)) (node (lf 134705544077493) (lf 9002857874867945439268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114358941237388) (lf 6715326490739862650896) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107989974220062870) (lf 918821191845249054) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 116009885696042) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 1071984262045827120) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1269907) (lf 711652310450946072) (lf 1269907) (lf 1269907)) (node (lf 17181450428) (lf 819754094670823476) (lf 17181450428) (lf 17181450428)) (node (lf 1990851) (lf 1099005866588143720) (lf 1990851) (lf 1990851)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 112161729380380) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301381) (lf 138546921832544) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040935630) (lf 9445579720543152078862) (lf 16040935630) (lf 16040935630))) (node (node (lf 112711552835717) (lf 918844288233209928) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 756691605259616286) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 950357387842568212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 1153012772662280230) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 864790094165737488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685041835) (lf 1116979577463177246) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 116011227922480) (lf 2056413) (lf 2056413)) (node (lf 17249042624) (lf 1098981670956531768) (lf 17249042624) (lf 17249042624))) (node (node (lf 8191210140077751713934) (lf 94568201322520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 98964503003188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 79791760605869320014209030) (lf 1135014318682636312) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12684992683) (lf 900819985864507420) (lf 12684992683) (lf 12684992683)) (node (lf 114912858300559) (lf 950362884595482632) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380159482652917808) (lf 9445579723841686962196) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 711647915559436422) (lf 136352529105016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 7379508364282998194206) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 116009483042852) (lf 974871) (lf 974871)) (node (lf 9445854497302812360920) (lf 846770192460939306) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2080579607) (lf 918813495263854608) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 105564391587880) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1098994319501459506) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 8781695117560772362300) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927599102173218) (lf 105563317600280) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57729259987013) (lf 1135007169977778230) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 1152996279987929096) (lf 8121032745) (lf 8121032745)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 127004935774343) (lf 94568603435036) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 116561118478420) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056427) (lf 9445399575458545303564) (lf 2056427) (lf 2056427))) (node (node (lf 7379454317793767399558) (lf 878301993499017246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7449600043) (lf 1135017065582231580) (lf 7449600043) (lf 7449600043)) (node (lf 5436448841) (lf 1004406080392364044) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320629) (lf 6936777502612443775012) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5435957261) (lf 105562780172304) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 105563720253470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 1004406082137194534) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025498824769596) (lf 936852081955274800) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 119307280490633) (lf 1116976278524887064) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341855) (lf 927851485944463432) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 1071979319478042684) (lf 942183) (lf 942183)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 900812289282998300) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 1117004865827766348) (lf 44535388872717) (lf 44535388872717)) (node (lf 128658162942124) (lf 9445831921022773657612) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 42333143965709) (lf 1135014320561684532) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405043) (lf 136347495694364) (lf 12282405043) (lf 12282405043)) (node (lf 696403) (lf 116008006647822) (lf 696403) (lf 696403)) (node (lf 9150688575524852891828) (lf 9003056033251550101540) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3422740499) (lf 7600770206279531741200) (lf 3422740499) (lf 3422740499)) (node (lf 31339772715033) (lf 927828391100006430) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 950367284923760682) (lf 1007709) (lf 1007709)) (node (lf 8658083965) (lf 846774590507515954) (lf 8658083965) (lf 8658083965))) (node (node (lf 4093878293) (lf 774711505085333528) (lf 4093878293) (lf 4093878293)) (node (lf 1663171) (lf 954868686199095348) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1153055659186454644) (lf 7852564549) (lf 7852564549)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 107212048171024) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580068) (lf 136350985551900) (lf 127554691580068) (lf 127554691580068)) (node (lf 14027432077) (lf 1004380791356112904) (lf 14027432077) (lf 14027432077)) (node (lf 7449944145) (lf 9445480644649884631060) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080514063) (lf 1135017070347386952) (lf 2080514063) (lf 2080514063)) (node (lf 29140480991253) (lf 819749700785061918) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 950373880517230612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926621024313) (lf 1153012772662345766) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 117110136283283) (lf 9150404794865009737744) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259547) (lf 1116987276863143976) (lf 12819259547) (lf 12819259547)) (node (lf 1826971) (lf 127558314950704) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 1044949469739221048) (lf 3252619) (lf 3252619))) (node (node (lf 2080579601) (lf 864790094702608408) (lf 2080579601) (lf 2080579601)) (node (lf 8412670172895966150788) (lf 918839889314283574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 6936723444023752441864) (lf 16040927463) (lf 16040927463)) (lf 3440973))) (node (node (node (lf 110510650499207) (lf 11543273500) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611185293) (lf 100062001020956) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 1044951121154342920) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 9445804903823055896596) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764486) (lf 774702708455309328) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702322573477) (lf 9150395795362336374814) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 950363985986175012) (lf 1777863) (lf 1777863)) (node (lf 1153058410315186392) (lf 7010609518202224869418) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10671562903) (lf 1116971880478933008) (lf 10671562903) (lf 10671562903)) (node (lf 1423205656064065564) (lf 954855486422417448) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8389369933) (lf 116011630624824) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 8781587032269226901566) (lf 3375385) (lf 3375385))) (node (node (lf 99517413531813) (lf 7822320290746845429784) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 954873085050912840) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 9445588724443871952904) (lf 136904835915945) (lf 136904835915945)) (lf 3424599)))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 126455112851590) (lf 900806791724777500) (lf 126455112851590) (lf 126455112851590)) (node (lf 8560262138234951729288) (lf 1135043458425127032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 747674507715854348) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 927848736225869854) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567661961254) (lf 1117004865827602460) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 53331750363153) (lf 1071979316256817164) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028069) (lf 846766893926121508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44533509398537) (lf 954842291477118992) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642841255) (lf 7527172388865490616350) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 1071972720931880998) (lf 6510288921) (lf 6510288921)) (node (lf 17249050869) (lf 936853181466918960) (lf 17249050869) (lf 17249050869))) (node (node (lf 972861642219094152) (lf 774706007527112728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292319) (lf 113261241172046) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1044951125180874820) (lf 1925349) (lf 1925349)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 92365419511836) (lf 57727649128485) (lf 57727649128485)) (node (lf 12248998395249496195084) (lf 1135020364117311566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909415) (lf 78069084061710) (lf 909415) (lf 909415))) (node (node (lf 9887797112474035109892) (lf 109964250579016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 138546921832476) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1044957718626762766) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 6936741474914936373286) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 9297870661063897497616) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 954849988864278558) (lf 66524279119913) (lf 66524279119913)) (node (lf 679963) (lf 1071979318270083114) (lf 679963) (lf 679963)) (node (lf 8658083937) (lf 8781496953679609561138) (lf 8658083937) (lf 8658083937))) (node (node (lf 1302559) (lf 756688306724732952) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 105565196894260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 630578718380752904) (lf 16443580645) (lf 16443580645)) (lf 3277117))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 105565196288028) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 1004393985495842824) (lf 14832738445) (lf 14832738445)) (node (lf 7449747505) (lf 846758097833033748) (lf 7449747505) (lf 7449747505))) (node (node (lf 5301854223) (lf 112163273293900) (lf 5301854223) (lf 5301854223)) (node (lf 33538930286613) (lf 927836091842150430) (lf 33538930286613) (lf 33538930286613)) (node (lf 729171) (lf 1153037513016737812) (lf 729171) (lf 729171)) (node (lf 113643491687329514818043960) (lf 8781496947082539794470) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 117110136283269) (lf 954868683783176208) (lf 117110136283269) (lf 117110136283269)) (node (lf 12013887643) (lf 819747497601056808) (lf 12013887643) (lf 12013887643)) (node (lf 2056395) (lf 140751649374256) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 1153052355081388088) (lf 3178761) (lf 3178761))) (node (node (lf 6509797401) (lf 7822239225953552613400) (lf 6509797401) (lf 6509797401)) (node (lf 15503794375) (lf 1116998272918945846) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 74770549178376) (lf 16577847527) (lf 16577847527)) (lf 3440975))) (node (node (node (lf 92918464454789) (lf 13087801372) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228259883) (lf 109964048269340) (lf 4228259883) (lf 4228259883)) (node (lf 8781650092566125265038) (lf 1153044109281198088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 6936723459416915230756) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973581) (lf 7526956208386795044880) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460757) (lf 7379517371482252951582) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023635) (lf 1071972720797663268) (lf 2023635) (lf 2023635)) (node (lf 16980599027) (lf 9445669807928862441514) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 1134986279391297552) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 92367433236520) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 127558314950712) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 9445669822222513602628) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 7822347312344609701912) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 927853686309896268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 9445669789237164769288) (lf 128108474212521) (lf 128108474212521)) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 86867861291036) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231115) (lf 918844281589432392) (lf 5302231115) (lf 5302231115)) (node (lf 16980467885) (lf 936825693676109836) (lf 16980467885) (lf 16980467885))) (node (node (lf 13624254603) (lf 1135014319085289502) (lf 13624254603) (lf 13624254603)) (node (lf 3288670225) (lf 113256140750876) (lf 3288670225) (lf 3288670225)) (node (lf 114912858316945) (lf 950340894765252622) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641205941) (lf 1153011673150717988) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 114908697043081) (lf 79173293146128) (lf 114908697043081) (lf 114908697043081)) (node (lf 855784546461073558) (lf 9150485867354883948574) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 1153044111294464038) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 1153029265336860720) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080612379) (lf 7379409281792660979736) (lf 2080612379) (lf 2080612379)) (node (lf 140750441922748) (lf 138550008840288) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 1098994321514725456) (lf 1990887) (lf 1990887)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 98967589650460) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027432139) (lf 116556689047636) (lf 14027432139) (lf 14027432139)) (node (lf 8523735119) (lf 936826793187803150) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552835723) (lf 13087801440) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 864783498035396638) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 950350790772703252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 882796790993518630) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 105564660170768) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308765289750364200) (lf 1116979577060327454) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 104576584825608356753915930) (lf 14160429104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8658034785) (lf 9445831941913494585394) (lf 8658034785) (lf 8658034785))) (node (node (lf 999886538786652302) (lf 900814493675225112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 954862083492184116) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 6936615357632695353352) (lf 1876165) (lf 1876165)) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 927848735823216664) (lf 40134926016521) (lf 40134926016521)) (node (lf 128654404575370) (lf 1116991671687872540) (lf 128654404575370) (lf 128654404575370)) (node (lf 100949364644900102929465358) (lf 122604673695752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657707057) (lf 1153002877057695764) (lf 8657707057) (lf 8657707057))) (node (node (lf 113809185431687) (lf 1135023667417153620) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864341) (lf 1135001674701570078) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 950352990869733412) (lf 729111) (lf 729111)) (node (lf 141303956300009) (lf 8560226090190170095654) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7822230218758660702340) (lf 105562780975120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004373065187482) (lf 954868685393788968) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810525) (lf 950367285460631602) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 9445615774628938547260) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 900825488791502872) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 918834385984782390) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1152996279987863560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 116561319460892) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288653839) (lf 12885688348) (lf 3288653839) (lf 3288653839)) (node (lf 5436465229) (lf 950350790235832332) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 9445498667844487168036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854089) (lf 9150269686876188377104) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675319574676) (lf 819742000042917918) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826967) (lf 950352991003951142) (lf 1826967) (lf 1826967)) (node (lf 2056427) (lf 846774590507466800) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 810731499300290584) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139101174472885) (lf 100067101638710) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 140751649374264) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 9445777915210640457808) (lf 3490079) (lf 3490079))) (node (node (lf 1026915284316102788) (lf 9298113859841822457880) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107132035271) (lf 954876383585796174) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 639588116121894924) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p29154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71a83cc4210ab941de0a6801aa0d715ac8354321905e207218fc31f0a0a0c82835c6f5095e143c33e906aa087410c368507582e641ce2918194a0e312bc837c67d098541b60408f9ea0d7130c3f3880310661c1a834cf9b1039419e03a806b0035419634086d49be3161c6f85063895e0ecc25f50618dea40123d3c8370f4d3ff67fe87a6a0bf408440d47eb906e1fac27444d18a46134282ec83d0fb320443ec505b8d4a15dc38f505986fe0e9a82bc50f0ae612bc33e870b035e130a82ac16f207d414e0aa84d0a0a31464827c5e50db137a62c0838f1bd1413615782fea097144c24a858aa09303846e55047896a1572822c09b0035410e27183f6a0831afc375503786ea40da0fec5bb03f940fe2c383931f2140f62bb84d08f031ef43c0503b86221ea641087a88ee320843b850398d7a1aec2d450378df61c7a40ac819102940d61488f12a06703842395031896215d4268502f89621342816c3bb099940ae25884cc9003200c400409182f20f64283408f811e001c048468f8d1e1a7c2d45029855e0d6a813c2af06bd409629481949bd318ec3924b4d8b0e0e540bd81c0957314a46ed4a27834603640df47ab8f7a1eaa4d7c9af144d1f866f487e0935f2d344d78ab8a0471fe4810c8371069407e35f817b20130abc1914b4b834a161c7c8835f02ea05ec15e49af969a26bc1c98b4a935f161c6e189af03ae289a802c5810d720e343914fcb8bda177a7d1c3d5083137d6417882c9be720c46f984c28f8b0fe43f0882f0f892ae60e68ab89bc714a46f14df390421f8a6f8c39702f63e426f6c82d1bd320bc41c4de382de06523edc7db1059376e0b981949bab1a2c34b85a88eff200c3bf4775905e1dd26e8c8011006208a6e3c6f50e15370e0b78f909b83148437541e9805a07a26ddc5750776133a636c5dd0bb6141a635c6190c851e8e2ee8fa28f0f16741b6c04d042d025e2da85fc803b378c7fa8dc71bb608cc04b8ded06da37541a38de905aa00743c28787105220643d787b506d609f414282831ba237cc6e085d900a6086c1578df5030236ea3c8c6192039180e2ea900486db376c04b87a2803b378c7fa8dc71bb608cc16a801c812f376c1a6834106a20d3c6ea809704f637ca04bcde31fea371c6f482d51bb608cc00e878710321ed41b687010f06209c3c88c6b18da025c3038df11b86111413940979fea371c6ea81dd04b2025c3018fcb2011370e3038dc30c5940762ec8642a037149428350198a52065a7dec5d90c323ef410d50118f0e20643da8fe49beb378c7fa8dc705aa0c1419e401d9fea371c0ee901103ca00746fa47b790121eda80bc1d91305405635f90138a4a17e43764df18e0218ac6e1c5950c85115e0d880b0888b111422b855c9b7706bc0d88dc31b7604dc01b8158879f0f6400d4029875212f41db401d8b7a3fd46e3801d005a00a40128df11b8636ec1d584cb079d40460ee85b105c6079a807c09301f202c2806c51f0a0d400601f84cb02c13e8e02c82188de300fc7d146e98dd213c43784ff5a0023fd46ea8ddb04f637cc7e6c5d91f99402e0d481a7003540266e090078bb24016029821aa007011400d50019fea180a3b0c8290ec13ffe0d9836a9ffb20dc40d4ffb8b46190a7fcc60d0b513fd61328ddb1fea37b47fc8dd11fee003c04e80a31b7604946e080f9127e0a1c6f985d90722086a7fccddb1ff2028c13f8dc09ff309946ed825f0c320a046f94ff59fee028c7fa4ff784ca3fca7facddb050637027f9c61304bd3fc62e786429fdf077c18482a89fdb17043164feb87560f3e22a83ce87730ea42d784bd07713fa601e82f304053f9e28f84d08f3f1144220855c8ee7209c3cf47558eaa1dca7f2c1b106d53f8e08680b09fc30eac1e74fdf80b2141a40bc5cf0bf91f063e08809102d3f7601c826f1fb717040ff4fd980a6085a3c7c8270f1d3f5e02085c704013f5613682029fa700f47e8c5c504053f3e315860f8c1e18442ae4fcd8c1a190a7e5cdd51bb6180c13b83171bd93f262d4801b042216a400d86c302fa0c9a7e3c6730d553f1638c86e10d551e8e13b8dec8ea31d443d14fc3875601042e383ca9f830eac02085c707993efe41387909f7b003c12f4fbb89e60c9a3b3c7f70ecd3ee63b187bf90321efa7dbc0410b8e07fa7dac4bd1389201e40c87868e9f170410146338e9e201c2c946318c62165c3194777906e1dda7d9c5b90bf503be274877b10421fba076c0ed001e03ba5c9c331067627525a7cb4f0bd22e4a7d8c253049a16ec2fd4faf814a15727d6c5d90f931834325460590221f22301cdd11bb609d46ea44778c0a165430144078b0a11da1fdc40707f6141a7d5c6190c893ea61b18fa78dfe1bf42d44fa58346006a70bc3d707b2086a20dce1b04fe385a20ac41b09de10527d1c3ab0996170c1e746178c2e18542ae4fa18a4e065a7cfc52703313e763fd8f9b905e1f823edc82f0ff51d4e3a987da9f3305540cb4dcb8b0a0f54210849d08e511de1ea84768c93372c6eb822f1bb9191e324859d0c8d0d76294819883371dfc401883e8323066c279819086b70d742ad835a9f2f16dc2fd4f958c3a188c2d44f938c3e18942d44f91834a0702295c51d06661b5226cc4af09b214ac2614f8f93d22f5c1958bb28137026c04f855c9f1b04dc15e4f8b83ba07a27c4c0370191) (ReplayFast.packedGroup 6 0x453602d8190a29701fc0cc5149857219e284ec4ef2139451e35c9104a28b17d42d448058f8e1fb440251438b8e3f828a0c505033144fe3ec87fea27b05bc0cc50b5937a149c5c48a4316fa02140cc816f216944ee1ea84a6a273104c1d884cca26f40843ea86f50c721c842718460a26b01341275133876219ec81551318fb220f439347c5876615a43e284cca0ff41fc261512f8b0205a435c874d107e1c8288ed11d107944b622d905d0e4144ae02d8416a25317e42fa83caa24f012404451218e721bd435a9120a24b00440ac51238fb21df284fc67b213d448631c87208a03140437742b18d820ac433c511f8a721c8288ec7d908bd446e37a86b50e410d661ac855c841312bc20c841507a20ec41048f9b097d446601880888c2f00540ac446f8c2e11bc21450b1866642c288bc3d508e544562128458a08700d41e448058cfa17948214423884615720bec17d1009444e38b8dba9f3b3e7425f5111810614942fc90dea21f1f443f250f98ac21a0487c510d88c24174392510b899a3e6c3fd858a8ea71d4c409510982ea006a883c6b5220b1bd43915103834a06fa880c5c3079543fe0668122a1fb108423846b38c7a1182356c6b30b321ab287dc5610e7619f487cc58b1f3a130a4decb89137a290a87bc175027143d626a8fc30605413e39f904ea1e716e41e550eda1da1b42878c5e507f143be02085c7040543b627183f4a19f179439f86daa12b107c22d5093855e0c7a835c03f079520de2108472905f18ec1c58726905317e420a48278dea37a2410c5b9078d207e35f86ec90330f54208481196fa290a404c031006a133a027c04f0a0d0f0e1e1902a900b05dc00d48038faa1f2a3fbc523219d0efe25883be8feb1ccc84947f38d7242523f8c73320d507a62d981e88123161c04847ef8a463e62155c1e305550aa60f182a8855b078c156425983c209621dac3a907690ede1d483b6898b12bc26241e783ba079a0f6c1dd03d911762bf845c898712bc26144bf895e12fa263c4af098d162e2be858a8e47160439141bb8b0606ea392c5810e491c862c087208e53160439444638afe118a230c57f08c1116e2bf845a88bf15fc22f41eb83ba07aa0f2c1dd03c91d36401874c800b2064002476b90321daa3adc8190eb51da641487688f0b20a43c247d190221f42274c82109d11fb6410881e8f9b20bc3f647c3905e1f323ccc8370f311eee3dd87c28ebb1fdc3ae47b190121ec23b6c8090ed9164e41388050b2514fe3fa853e8fdb1fcc29f44e98fde13a23a6c7f109d108263f684e8800b1d3400241df83be0822825c57d20953f162db8fc49b77147c2ba8dbaa1d705bc0e047278b021c9a295c6b70a5542362bb908ca1d314a485c43b980560ee27d5c5d91f550f1e1d583c6879b0eac1e64679896a19e209cc4b70271135625884d4899f12c426744d38962134a214c3af08510f261d583c887970eac1e544738b0a11ca1f0c3ad07c111d62c2847488e3161423844798b0a11e2873c17306b907162c381c4837f161c0df41c18b0e070283dc39720f543960b68192a1c70a8486041c78b0e071a870c3d70a0d437e1ea84a10831437620f8432a1b7289c00d41c38b0e070a86cd05f0da9435e2cf85fca1ab05a4189508d89621a8c84650d38a0a0652868c58507aa141a867c195033205348334a278b0e289a866c3b10825432e20085069be70e5c0bd8322906712f46aa47e78d0a37ca3f1c2a50ccd1f4e04087cf82de3e7a260c50d095e15cc1d987d309821f9c3f18803104220cc3e7870d036210ea3e9c573035e06b4386843b1066200c3e94df3895e15cc1b48df2a137426c4194df38e1605146f950c98a3a19f483790690dad431e06c80dd003541be28e857320dd43162818418a1871ad439686f50ae60da433f882d0e1541d60aa90748df31be437b85a88f8f20843e350c1840e3aea85fc6d9103620d641b8581106a1c8a3d0c8190f4142f66e886d8a1771a6c37550b98d7e1bba85bc69b0dd142d60e68ad0a067161c1ea84a1206542ce19890b18d6e1b62829c52320a542be061801a899b12bc26043bf899a36ec1df862ea15b179c7944f7987663de2855c3d307ed1e6e408879b053542a640f8821101940f6290903ca14f1bbc2e98506a14b020409450538d4a414a851c5b50b511346258857709a142860d484250ab92df65c481cd16f9427e257813b098542762818192a137200c3f347d5906e1f5284cc6fb06f21a6c38f50978df60de481350938b021ad484950958716422a849c63b0cce1c9c848d02110152df65be8ad0a07b12c481e508989be1374189502d895e143c0a286810ada130a6ddc4b120592e362588dba96fb37c45be480f9022203a5becb8916fa370c4de4b8589e614143754b7d834a26f44d78b7d040e0e1c5c686b902de4244849857d0b0e07640df893f019a03848448b84a1271cdc5c65091854226ba847c1d9127d42361df84cc9fcf12c42bb86a51fcd40f634c903c9b87161c6e14f918b0e3e42829c4b10aee414a3dec16f0b0e06fc0cc819501b21ef2324cec3048619223dec14b20cd1e763de879ca117081c18950898c7e1c9c14d9087907a4216408879a937b075c4de508384ae0d8a840c4b120a520b636a8321864220b283fd0690da941be257814120dd41f60ab814f003541ee2c3817b034a)) (q (ReplayFast.packedGroup 6 0x323c933d26903de499c935925f8392497a935c587158e075c4ca526783de13fc2c384ed0332052c9358889158e07649338920a4d707340e588a324ce24f2934c1ef09fe161c2768a37141a21b40e881d312f6241c0cc814b24cf02ec833525f839a26da92dc25724b609ec92f5265946e498e506926183a225ea92fc36703de153c2a684ff09da0d8c1768195198a35040d7925d830a25ea92dd25504de325a92ccb61157e495e0e68a2ca4ab161432352538bb23f626bbc02503c9353e2c285870146014c078430f861e35dc6a0823719d133d62f382a106623c22273c5290ddd0c3e1878d4f0476338a187c233047e33d2186c30f09ce0c32046c5250a520232928c18d0edd493e17e84cb05f54936051825ea49718342ec864588d219127c5c0251f1549262028fc2a48f1d0485d52458c7e1c92921c3d309021172920c63d247f121c22f523d8d6a1ccc390523b8ce60af24e5ca5103ae272a60ec491183948e623f8483183d30762438495183948de306862a9cd739ac75682db1ea548d6025818d241948ce29085770d3240aa883c72d220d48c620585b9006a0f3290ec52902aa40c490e84d2a45f144c240858aa45b04d4050801aa457144c914c5650b15489e4ef8dbb13c14896243863924461c8426e84e30b1644fc22d5223907a20fc3ec880108b6136c2c552218a4601d40a98192a43f144c24a81628beb17d43764fef8cda3fba90ec6bf02e61bb40cb921b806a16e420583caa433184c2e082650c5d485e2f385e516d148562f28878a3fb28948e3c1d7135926a64d48b3f238e2aba4d4d1fd1442075c4d45213901e1ffa908c5770af23f82907c3e30bf52d3e4d785e7169d4836018808ca41712f45b85209800e00440ad518d8a2a12448c65207844a08ac74140cb802e0034065520591c217944664fdb80663f6a8c6c73f231d1b5e28a873f231a1b5a901c5770d4616fc8155201a31a1b628ffc1cb15d947f60e681d1131d47ee00a8160a3f340ac0b051f7839a2b728fac03702c113164ee84c491ef126c24888f6a3e707644bf51f1807e006a8f7c5630b151c46388855ca3db158c248858aa3d70394071801aa3d32bbc35b8ae2a3cf00f402084cea3cb14e422d51e38ce647862de86aaa3bb40ac8ee902ea3bf40bc815813723bb00fc0ac51db98da086a5c6c51f1719431e01b803b099d3e960e090c702f307040e281c302f23e92036c07700da006a8cec03923394766041812887cb0f9452c43a386ea0e4c1d151d7834a070a8eac4f30a06105a8e9c3dd01be11ca8e8c1d11421473e0e988ea838306840ba81c09cd3192c1c5863f1cd147361668310a3971e341da50f7834243da8e4c175207d0c8636a83210e1d471e0e48a02a2eb15e48ba51c5834215728e1c47d2383107c22f51bf8e66281a8dec73312e546ee0ea91b983ae25b28dbc677057944260bc9108a36b0e4c1b983a28983123c260416782d2059c50951b38d6e1ad453a50c98d6e43228d8c5a30c5d45ee06b89dba2f606ea412c67f0cfa2efa3b7c13302fd136631d8f72881b17943fa43eb8a2a10321f3c4af07ce1f7c3f48f9b0fd61d5440e818b07d61b5a262c6b913b50fa682f86d887cf12bc26c84c507d2062c3b787550fd620941f343e987d20fc43f5881b0dad46be35c91ad8e4e46ae811858a881b143c28e89fa87ff10341ff8506a353174c2e88506a34f158426147c5891e1f128d2c9fd0a2e30ea8ccc5690872443c2614bc9a3321cdc5e451a38c7646861518664a33f1ae40b1c1630b1546762e0826f0405466e07081bea3331cfc3998bc6a32f158483f51958d0215a483f5193876613328c8d09b1b8d436633f86f521b21c8a8c7c6d5231b37442c549dd8d6a1adc4ee518b8d6a1adc5f451898df60d8c7f9c2691fe5461e12e85a88f571eac420503b8d7240ec41d5185810a20d60b98f9e873f0dd41cf4163906a1fe20aec163001605728c1d13f08c146062ea821aa2ff18ec393517d854618ec333439f87220e7a3f3c6f50fcd3fb63098feca2f7448c2305179875e15728bbc5c50d510f9e1f386d6a2eb19ec81b51738b9e16dc2d45097834a425a8b8c039040517de2f885f70b5145be2de8ff8a2db1bd4383516b8bf21bba3ddc2351e191e363dd878ca2d340bc815815322cf16fc1e547d78346038c0df43f78bca146435a8581083e0f4c31c845b0fae1f641fb883d0a6a1c828b2d021226e1c94066838703890f861f08506a2c705147334803900610e2847c4bf20d341a436843f78f8e13a41fb8165211d4586342814506d239923a6c6d10e9a208a8afc16b20c21ae4274883aa2bb167c355515b8ce21aaa8aac32d0da9423e02d819897130f542384b7d82e60662568ca270fed290e2ba9031099e19ec1d890ec937b14e421c4811971226f4408852314862df40e68ad102de423c0cc515380e205c480c50b581020642847c07f211d2e2e01d83c8970f170c1e64b838ac2142c24683b322152de606f801a927f16fc1e648a58bd642ca408c811127e45545c4481197122e1c85a8b8322a62e2c39f84950a1626f44528811027643e45218b79029605440e68ad122b305bc513801b01ba440a408c9bd032201fc408515780fe06428a9cb8922a624fc8aac1d91485454e4de852922a62b440b78a4322962df28a9c1cd14854546402914f8276) (ReplayFast.packedGroup 6 0x74c422529b839a2112945d28b253307440e68850a52f0e041d3529586a61572468c6fb0ab92326468847d091a2322468c8d10902231a949c7d10ffd4a461d583ad0102149c2094e9b91821cd446248e78e5616a474d873d0e6e239c474905911894a3e0e6888291cf3a6c2d4928711cd4a3629084cea51314a425983ad0d7e05cc28348e78e6e1cf447487370756003400c88e7110e48cc0b081cd03ae22846f188689e6f21640eb88769e6307bc12a4ea58a4a45aa74dc5a9251222fa748ce911d4a3a6c1648f449d4b0b0c1608ea49d233a4479882d51e6d4a2e43181c911014a262d4872b074e0dd4471872f11c94a1e39f873311c94a161d783ad019a035c23c88d884170c7c105820d20163e9c1af528386ee4a060f782fca4ff036c2138472a4fb142c2c551458926199287dc4cb07991c3e2f791448e131c24297870e971f145487d494389fe13b404181989283028c30c825e891316144a08489172e12145c844898912125c5c749418b0a25144a18481128149ee0e68922a4f31cac1d3527595b649ce4e381c91499499e0eb8adaa4c307444be4feb807616fc7f5525f8126204292dc1d311e932ee2a58541081e102c22c40d181a232ea8e7c007001203c2813c18512f93fce47681d912f1363e0e681d1239d027604e8ff29af71a3c3764d538b7600e40ff4d4f8baa08526a2c66d055935062dd824b006607fa62fc24918bd34a63c5875d00c5348e2ce862e9a3306cc25e8a4a9a1f074c53f4d0b83ae26aa682c1c9140933e6207808a99db1ed43d082a899d3074450c4ce3912233760e68876998b32dc53f81d1130532de0e481cd13cd32c62ea82189957073460a4ca9961e28540eb899c99432c341d98b0698cb31946a08ce304423412632cc6519ba08cc6854c65844e087c6744c5f8baa315e026821881270ddc0494c4f839a2a0a4c4c391073903b62ec82148127024c2c289890c8e03b46558d53189e34146a0822d18be49dc051828d1a4503b62c38585194203b40498989189e191c6328d0b1a3208f462b811d0cae344a632c5870b0a03b43238227045235ec632811d0cae35ca650c0931312313c6504ca580a6084a650cca5044e32c2629c2b50cf1313e10e8c4f18a632aa627c21d194232a465b85d5042e0134658823d189d32a611f8cb099430874629cd4f00a6496c10949899312153c2a68c5306c1323e2a7854d204d31c66768d45043e343a629c09304ca25aa4c4c9891a82314c685828704f235ec9338d2898a7262413f8d409313024c4c4823f047a25ac10e8c5318e209946474c71862e31c2629c54f0a9a314a4c4c09312d6153c2a68d4513120bb4629c26506c526262c284ff0b0e13b40ca8cc5030a06bc4c480d712f125ae187896b195232846a0496b861e08746718ce9044e08f466e896b18a532a610e821f046608d4685896b18c932861108239043a0c3c682896b18bd31c610a82130baa01346384c85809a084a640c2ef06c525ae02682918baa085a049d25505220ddc4b58093194232046429278990316142c38c80990b0a1c0d88d449903283406b8a3296db0bb41b1409386ee153c4b580930a9a13fc276925f19020664176927701460d8a22bc377074d024e4b58377052202b415f858504e6024c6a784570c8e2db46bb87890f6e32147f28d8e990b16146424b6d99ba0a0467c4457857e49cc671409386ee0a444b582bf0b0a32845b68647012633e46a98d8f004a35dc07c878b0ece115a5b6cca10c7616142c38acb01ae2db2650c5850c8e32ec642c63d190925ae1bb8291015a0afc0f78273195249846508cbb1956194465b828112d60924652496b995602b42c28c4f021218f431d812112d532866508d770f161d9c0129275201e0a1c93cc1b11b1d49d665092739aee1e243db8fe51a8932866718cf9050e3282930cd4f014649dc1264b59a4c22b2c1c48b58a4c30e3c1c58abc9f5b21b483389069a6f0c245154d01870e0e72670c6e10d5132a69398ce0992f3eac1284c898a262fba642c63b16d9320627f84ed24c131f610b80130b5131e60e68abe85230ddc1484c5b83b22c3a148c58519120a443238c96989b011c0ef42918522322462682bf18fa00840f28c850f161d74134802104e6016c2c285871902026407880ed008a014c0798063030231e413a8c5b1a6d31e668c8c5ba4e6094492f4c4d99120a4464285850b0e31341398c81013231e40788c5b00a609d462b4c818b0a32047d68c8f195209d46524c8f84f209fc6804c819a6e09e465d4c798b0a161c04c8c8e989b32241488269192e31342c285871f5a320413f8c79014649d293bc5850b0e49d602480f099133224134829124ea3222647c119191d49d62c2858704f60a041438d011952014c04c80f099130a44642827305020a1c6408d4f18f10a462c28587191249d469192551aa60a44655809901e2014c1468d04a4eb09a46444ce1a4ce093a63ecc8518fa3382939c5cf0b0a1f22938c18900c533866708ce324aa09ec67c526f982a49b60e68a84a4d718842d4526991ea24a40e4890e98fb32141348c7ca4cf16147d5525b8a9e153492d521d8d42487292dc2af06c5323e02480e8990b07bc92f8c8f09fe13b40ca926704ca3212647c1ef09fe13b492d8c8f24c3065492fd26924be498451b52698b0e49ac5064c8f85e6))) (q (q (ReplayFast.packedGroup 6 0x4cee2f386d28853186c214532f8bca42c21e7c3ad079d2e9619c8333174944ce37c932e8ec31d843ac46db8fda1f1c36d913307e9138627087cca673107c23f8432a66f16d42fd53358cfa1c2a203c4a1080d4cce2f2848f0ccd4cc623f80d725ad448e23f80d70376448c96b532f8e3e1a447c9532d8bc217945f884a10a3e0f54995c083083145762ca915ca653166c2d386aaa64f086c1ed85d908f14c966368218a5f7165497d53238b42169c36292d0a64346a42fd531f849a180c12a531d8b42085a300c5a1075a16941d78600a6370cc45d3507f8a1e41fa98bc099262d4c661c48be8a62f012407351438082450a7bcc5e51ef114fe274853e878f16fc1e35315807a0802989c2a706c54c462078476a61f020c129530d83de0c0a983c6c30d823e4a21dc5e5260d0856109821500ae31b21ecc3d9201910de21b852d08754c2e81087fea61317947bf4efd9e0a0b2c77e530785461fd2982c743074d43ce20190f2a607143c838530183de4a0c97fc34d04e518462df86110c554bf62e08200a5f7167431552f989e213cc19152f78b46478297ac049010d3d5e7868f570ca23d52276c4ed0ab94b6e33992da8b4716642d1862aa5e7143c28c8c22a5e3107c23e863f24461c9a977c47d23dd4bb67cd9070a5d7037c0944b7981b62de2974c25b06c14b9e2e28200a5cb033409050d98d6a436221ac7c3086944d689a8254a5c714542b186811f393eee2788fbaa26b44d404452e18cfa3e7289dc4172276105296fc6f502c54b761ea927ea2ab1adc8aa4f9d891a0ecc7ce858aa5b7171435550f5a05e147c87a43bf8a3e0efa8d8cf8d0b3246c296cc80903254b5e31e91c0937b14bc4de52d58cfe1c22606c6b70d6a2f6a5dacbb50cfe19f45d74bb5976a1a0460652d383de0932968c3ad0966141a967c56320954b3605d80c100354396291814d21c94b2e15992c6a59313ac27c8192a58f05b409c52c589d613e40ca50d389e2434a942c081250a4a92961c419082616e47f050658a1e4192960c493092211fc4b452bf90fe006a95ec875003501a60aa915680cf019c00080688da71b4c26e86daa5771ad495cc6390e4e41748e052b782e6452a95ac88f00354ace44f801aa56305c40398192a22f128488b51938ad2464a912c73724491f1628687c4a26f1cbc89b504f8a26413a237c54508dd43e628a90f8a19f144c8675239890e48e27f7c2c71fdd20be35c882ea55f05d40df51a587d6469293ec72f104d42c628e90b0a1f7158493e45c38b8643ea928c5cf012d425e025925083d30e5c84b41dd83ba07a27e9c2f91fa5423628f908ca0b71bec1bc905a8fff1ad43914669a09612543ff880f0cd1082e15781f703ea082a806c4b12019116e24083d308b54ab62ae846f814a11ba416c6b5105a371a955c1a50b0e1bec2bc855ca54f05bc0cc8a2720cd237e20f9242915f128494848ab91be22ac33e88aea50b16842cd85fc91bf1a0433f88dea42b41b40cc920580fe17fa714c8391bea1c1a436c8391bea371a402c8050b361694065862d0c561684945929d018a3df471481cd033e2334902921500fe21b42ff9284a42b3df4466852921ce04ac0908199116a11ec24f80cd02ca23641e988e513b718e41c689daa40b168400985e10bd248144514e29819616942cd862b25164a747be88050b42004c44088790a2638a42f085e910da481603f825321ce086a7bec4a3252138a644080cb110a1cf42b2859b0b4a18b494e862b018a20141d583af1c52116423d849f0b1621f43ff880f0cc218e44434e2991024a7494585a10b36004c2a0844d25124a44095887900fe125443685ff04323d3c79082271dbd20162cd85a5019618b431585a70b424a2c94e80c5100a15d422686a9252217ec9028e29110a220c43c887f1102125433e8f7c900b4a7494583ab075e116423d84a3240a426c7148885110621e443f88810e7a48ac5c787fd027645344024e298b3616842fd85a50b4e073447088cd11ce1464714509b8756169c2cd8523099e40ac0aa86aa9c53238c2b988e10b4e166c35488db0cfa38a40d681b111bb130c84d8708900b21e443f88050a1a146446e418d831a141a300c64308f1032e95085a10b364a2c94e80cb010201fc300886d240a4854942529f86ea0e72942c8e50b4a168432182a10c763c9a90ad2a1253a4a2c0658081253e1cac03f886d039a220c43c8887242a0cdc198887310ea0dfc4c452158d6a125428a90511036208c81088010b1614bc6f440cba50a4854945929d2542005c2d0859b002606dc2fd92910942128c06580f102414a1690a928b254e4a748ab92a1075600342d28019002e16842cd8013036e17ec2939185252212842518641043603c412681ef02c215dc815867b250a0734441887510e621ec954c6b7065a46362b1918ca50b238445a88ad11ca4a14196863b1c811c461d583af096615dc388902aa42b4a2c953929d22ae003400c85a10026094c90a8f3102c2148c0cc81730435485645381cd10e1481690281cd242a220a953d2a1254d21b645181cd10d94a9e2d08013042e4a2c2cd85fd254a4aa40e688a3240a4a9a954c5a10026085c2cd85fd10da220c90a92a785423c246ee822d1d854a961d583ad0a4e105a951d1d51f3d4a863a0929f86ea0e9a94ed29d039a072c427529d9102) (ReplayFast.packedGroup 6 0x2ec453f80810a4e1ad42038c090a1e05148ca832d267e0662203ca4317f629fc2b8819f182a1ad46628bf10a4e02043f58bb104121b1c0db84b10aee439402192d517aa05ac1c686fb0e92101c40d87cb25c2136c8389131180212841cc8f70a26318e48989094a0e3020445f847b08fe30042c2907125e305c483652e1865a15dc85991550db22d8433d932d205630041d893388337066c0dd52d5998a4b54521d37122da290c0e685630a2a12442c587f920422a144178a64a3ab158c9784c0d8806048a5c5d13f0b151fae3f58c0d17f63314104905318120ecc53f851907c61b1c3a4848f1716455c9af813b0792464c3f287d106f23d7c7bcc1b1086d2e2e2f286c70e920f8c23b8f7907922e2c0a88e2b035a39b2606c7eb22da33141048c0d039a14642b1848d0b161ff43e3807f00b6414c53e83b323aa0fe2606ccc50412414c0c881cd181947562f58a2c981b04ec53c8b8314f91fae662820920a61fac0cf92e10102149c5be8c0d270a2fec6048c1517aa15c4287838d02d6101c40d87df101642cc5b0915726be41b409d92c3099a30041d8847f0c7247542f08660880f1ddc81081bb0e4e033431a8639080e30029c2c1cd0fd542ce2f390b2a6f705b40a58192a5c34e143f5ccc50412414c2c1937b095e143c53c8a7f14ee15a424880810a4e47bc5be87f90ff61ff453290211f361fb40b586b70fd60f4497090b3145a2a149af838d0e4e4b0c31c8a7aa5c3149c040850f0bc24b8420b9157076204ec266537ba0a629f29bbc14109854cee1c1930ca617020c1e04f958946020c6dd83bb0d2210542f88f94a5db40bc26a851f1f854b2e24a849117d53f862df8fe0a2a345444d98337139d454619c833b16a1450623d8126a19b4b3409045c3807e170a278c4f1228142fe2679101205d423e35a90bea0e3006c805809b0aba02940914c4f903614bc985483582964b2a40ec1210256128407840438a4e054c021474da426199a384c69122911a560668dca8783128c9a642098412313c60942098b060f0434a84af0cfa143c6628835211e20745ea816b0d6e082424f84a318022fc41e985e50e990826287867d0ad608245f885e50e110826287867d0ad602042938208903b331484786950cfa20d465b8bf10bca143c838881d0da21ad460a508f839a20d2838cf9b1bea305437a9056841308242f086d10322207409d92ec948732dc66248358782331434a850f0ad629fc41a8a77092a412c5c791510ff920d6287867d0ad6160c25180810a4e20d4532816b0d6e08242f0906d211e140c86647098da220747cd8df520e206bc3844695998a1a54604882d839a29f234ac3c10d8e1a545218573105a4e1428c933b039a2ec45ea867f06d20cb435b8320a6771b1c3a5937700d211dc0e6937b242e3d52416ca430ae61b1c1e086950a4641d495b93850a3207345d88b610cfe0da419b882d1829290e36383c10d2a148c53f85150aca4e1c3fe87ed0f8e4cec53286b714ee179424a904f14860cb40aa8a568d2b128c34a533b8a4641d495b8a57145a19fc99d53878b16412c23d8a770d2b2e340a981550d294e160e68bf0a2b7474c80546958a4615d42588b8d077602048ad814d082613ec1e7809b084a1a529c1c8391f3637d482b538183de4d8a970c5e7145920c619b90c287834ddc1e0883113ce2fec604867d0c0a2fc4040819102761fc460a52d597e232de0b9906c906345b49bb83c11062073453e8cb7010212445c7813b032145b60e68a78996f159428a8a7d25c229da418ccb713050f069bb83c122da279c53f8bb10a460da433f92d5105620c481087ed26762d8495b938117a945b61e08515039a159453c8a570cfe12442c587fb1bea45b4542537fa1ca006a1e0d37f196e073483a8bd50782206c8109381a0c2305226bc47f18010f069bf8cb702aa07345fd937720ea4dec0348b6117aa4b2c2f388bf0a4615cc0cf8583114a42cc3698bf109ae19ec04092b109a642741e0801b182a1bd483088390f9a107c60084a124fd4dfe9bb8a7f130629e428a856500d241d42488a2d14ca162c85ec5e70d6e0cc485e508b82d60e24845537d8b7e16f4815537b93ce2f54034833116c11d4e24183d301ae18f43a95379890642aa9bbc1d1039229fa41bc49f106d4dd60e68a56a6e717ac92b5371839a29da9b7c16b03754d3e19b934ea6db12345f75303a20e1f84981536b900248ba359c3d30d651a5625183bb08b10ac634a82b0a6d3012400d536780ea0642452c51911494d962f2898495332aac54783b315314b2e0d392ca927f24fc22c536380fe06649b0c255049a05c48c0535f80f64d760a88190a6b7112c5c55359893e49fa9abc06b259a049a9aac59b00354d4e2d681ec92f725f40f7897aa6a316cc0f650c7a18e0322021c3c11012431c8f38042a60715ac981534f8bd61b4a9a6c0c502554d2e04c812aa2b736ec2de915aa31f14548c747538cce1d4c23046db8bca14643f686db09c64142302c48f0c094d268a18416a6770cdc99d5347979a0cc45ad46058ad20ecc2f2860487b305c41ec533da67a20945e253458d86438289dc3b10bc244ea302c5190c094b0e1ea84a125854d0e8338190a68302147d0533f82e62f5299ec2bf104a1a0461e508f8a1e423a876c5e10cf61b42302c4bf0fca3e6c302881d21d9)) (q (ReplayFast.packedGroup 6 0x386410f8e1c9c0f382470381b11c91382670481b11cae087c7264e099c16087c70452b9921629740e98a109c2306b40d78e10989b0c2462641eb844207aa1e7c527079e006c0398412a54b1cbc8a24ac996e62b244dc81d714712b269e08ac920aa2d8a948c16f03324a9c942c11d034206fa92dc17101ba06fa88ac0810a4e15d41dd8b8d0946010c209814d079e02f488a4e5b88fe4ae26a9c26b1aa50b3e72d82db059e3cd272dce5f0586396a0a3c12d028d44c64ce925b13cd0bc61788f8c8d5716dc36e86aa9543004400a80ea952f4e2c60848d180122342534c47f22611c4623f92ba8daf4bec04b437d81023e7c0b6817114d24a1496681210f9e064436b83c1103a002405080a302c20df422b827305da07ec7f0871125f61c4c1b14a69810206447cf817302da1b5c293938114d24d8a457c6d70102149c45792b71f3e06440b68a9701824e040b04a97915e020436b8f9f02e205b43e781910a4e4adc9c0881d00120582534c1f102c122be36b808107824a14836816f02da05c40b992cd024204ac066847b0942250c53493c3070222bc0e68b2916622ce428592790b161fe43ea91c10c722d1a457c8af156929a639f851501020f0436b928520da05c40b692cd128604ac250847b024205cc0b7858b0ff21ff43ea87ed14d207340668a9721662bec57c91c10c722c1254bc0cd15864b5c5624a698a2a29a450690b3142529a60668a9714d629a48e0863914e92a5e28a86b721664efa4a1c5610ac6159c54948d181464e62457c73714e22a5c5508a21071a1ae48ea4711810217f495146d781020f0429388d125224a9494288af08f617844a18069256e3e7c3e7816527860eac1c08577073a0e9c81583870e2219ec0ce92f10dae234c46c912311354bc6435887b224621f236bc56701962234447889d065a1adc36b48d18102439446892f125994f162b885731861480628a9200a5d7128497553c1a78228e2468c8d127870dcc98248d1810204ac2508121096215dc0218f9f03221f3c27f817101e248b405288d0a78307345b953bfa77e073451e53bf8e6a0e340e68a33257228c29dec255049e013410d4c4d8f1e1dcc626858f0555374628a85e52096374436853bb8a5206640ca8049006248b29aad35504014c5601985bb040113962728312a5b312dc25881608c9f4b64794864f1e494b6632b86511efd4206291815325b13ce617c93149e6700240754ea78a464202105c39104153a4e7538e931e720b547994ea7a7763a9c1618f46a7770b041648e9c88bf1f54810845ea773081c14d53b78a521baa9dac023036602c27c5c2371f153a067408e99045639d21f0cc6d07c14ece35c8312a0bb0dcc1ce4819893a2062738ce711eb20b6c75a4135826a0562391c4b1096a1ac229bc16f220514d635b83312115117e230845f09c6447a077c0ef0e4620ec41f84e90efe14dc0dd40ef8a7a14d407781ba88c71c9c82e8462a763295c5d881cd15c91d3e132874ea75f03cc996849917e11ef62bb8699206d186e3de81a1254d097e30d825ea2ef45dc17f53ad8e6e303a1e1c69d0a420f0a96bc47f25ad11be2ac846ea34f142c8d3526d834e49b2834c50b20d145263609148a5e714549794611888218428c9c50d23254ac629392b0a757068495743e78a360f9a4edc16b13b545a62bb9168a43f1cdc90f51978a1e465a8afc58122bd4ea62f686e6a74f1a646dd53a585de4e8e33986b08a0313bc28053a18e6e257a3cdc3610f220c9a3bec79b0ef94e7e2f683d70821282e39b8a0aa73b1714358539b8bd219a29ccd2fd04e54e5e35e86eea72b17b4377539386820c9a9c8c5bd0d611bfe37e86ff0e1e3e9c35e86eca71f1c1c16c870c9c771bd43864e059c0a042471d538d896e12d415e538b8e6e30629c4c7370e7a306a9c3cc190e62305a9c2c3db08e52f2e39b873d17954dd619787f294131cdc5044c498e7a1cdc62447c5892a1f1284cc741213140c62909030a667142c9994ba5974a273c19689d4a6e7006c96ec4a125b943c61d990f0a67f07bc17d5339884a02aa8bcc4b322f145de8bb82faa66719ec8d3532d892a126c4a852e18bca198296ac5651b8d49b615b92c6a27325748298956a19f127c83cc42108e941a62b084be899f161483c43c5878a133a823c2a3019e0e3c31d829891f3108447c5045884212745c4482d8b523e9c8234295866e1a0487d8dd1219d08261048295101b18a440847eba0d2130a3e5cf9b22711f162438bec852b1f2c14a8bfa880f2df46ed805b02761f1214ac407052a1f2c3f58bb118121816340860487ef13e40b89044852b1f2c5fd87cb080e0fdc1048cc5105a148c2bb8a7f17aa067c247832d0db61dec40686b70a32179436c881b0f4e05ac1c481bb062609fc14a933287ef1f2c5fd8209198a148c20392b70f960fda92bc2a10fe90fde1f186c708ee05cc2918577096222fc5b08c150e9217ac24783f71b52300452186fb0e3e204434893071f2646561ed850694870dec408482da0a62ec23e5d16d14861f2c20392e3105941c62f583370db11f2e8b685150ac6101c246858b14861f2c3fe81cd0fda299435b832d209d290e3f593748f9745b42b18cc5080e148c95b87eb26ea49b435a848d0f960cdc92b47cb8a2a162c3fe87ed26e61b62203c7eb198a290c5fd8bf1182a) (ReplayFast.packedGroup 6 0x22de1b8839c90b71ae4467838b0c7e447c0eb885b1efa415445b485b90b2216c1c9848709463dba470c8cf001a006400b801310ee22142438887257a415435c86f50716513c42848c190f2145c7be88509107230c39888c490cb448444e888311c2075c460905510c9448694788e091a703ac29b470b83ae21a2270c8e3250e15fc89084e11072234c6fa8f9d0e1619f446d52b391c623549c088e8a1371ccca2e4f9d8aea426a720c50b1f3938f606588e2908b210c0eb88449c6738f472083091c653a3694e889b108e07644354da59d2636947468e8e9b4b3a4c16c8e8e91b30eac0068019002e004c44c92332565233e9e088810ae615b446c48cb8756232c91988ce914714a42d0859b02e64a2495b906d114617fc46685e91b494f062b293c0a8af00342d3859b0d62515c5c290248c5f16942cd8741252e18ba9e0c5670ac222ea46cc3ab11c648cc46d48bb8756003400c801700264afc919888490fb1bec43e48978d424f0242fc85f117521f62c381a522f1217e43e88d9039a075c44b905510bd4f0629193c0a62b092c98a52d18d7e161c0bd92d0a8c7154c2a685068187030c03c812aa8c3184c926545f8c7a301a655ccab1629306e60d93871889517639f8b76a8b715dc815463186ea0dcc3184c1b98361cec60a50c59f3e149c86253a58b8a4e92799c161000e3cca86cc72d21b141ce0aa9072a8b31a148d3545780320582a2ac2331d8d4606126918104a93ec610d8fb09c1b06c40d78e0c9c27384c0d88ea2a8a705bca095183a45e0f4c8c1425f94a6272c408825f0716479a12fcba30df637c40d2903f07260dd48eb8a4109f20d8406680e101b21ae412f8a491cb64aac5235451840a4c3aa27c51702c551368258a44a897121c31c8e48a8930e1c8eb523d871647528f3cdf1148123be47781cb23cd47961e984830c72479491e4b9f84423c22528c6471e55272e5cf8a5113954f060aa84d295bf4efc15b93c094a350f456f8a51173d465e34086b7065a465aa23c15528015116066907aa88705bc042835c89c31bd435a847f083e448431c912d09c220e28f3c1cf12f91fc60a087f09fbf479c7e848ef9212072447743e19fbe0f82a20c1d911f5471625b91c4a86b103c2554ba390222e8c1ba9434a87f50e456d543da0aa2042a1dd05515b550e60e58944a86f0dc41d354358e5650ce1d3881085e319cc1784ba397462e7c3978ba0a86305c40cc4ba38e7a1cdc5d1537582d24dd2a17c3930749506e2bb84b124661a6481e86e91b820eac2dc803f09fa1af435d81350c1e16a293cc37524f149cea0d9272a85b074c48451f1810241b4708819102da47c2a15c0cd281950a60e68acea84f1ea418a5267a836499aa12c013003205fc96854238a421bbaa10cecd046e3aeaa0fd3cd1b9d507675e8e3905163b9aa0dc1cd24c129460e68a50a833148c8154c4d825a31326a2c12d1a89505e01a9166a82b0bd47e8541380fe0d728b5cfb709a51e3629286bf22d50ede2d983b70f1a0772a08c3d32219503e0ea89d2a81b01fc090510d8c7e4432724ce4921f5502e35c911ea4871cd428a84812812490c3ea87d90ff220f42c5852f0ffd502628a86b50a7214b40b147dd8d6a447a3cec79d0fb9501e3d490889a0734fc69e83091a05447e917863f0ff21f54810911f08b550160a084cca80712c481e9233007e1e7c8b34359834a15721abc35706b14dde2b69376a8031a8481853ff801e03229f6c5f927d94ff683e902ea7f715dc2ae53f98a52186a9fbc6bd0d763e4a9fac07b032d4fce29492a6a7e346a42ff528582de289c9429066a1a3149486853818ac611f49c053ef8842372c1ea84590232104a9f6c525083111a623486469e73171479c4f7b820e49c26fdcdfb1f0a0fc47bd53eb8b6a18aa83fc68120fd4fa6150833b1e094f9e0428f9ea7cb0a7c9dc53e3854218f414d53e182da052c8125267932e499c50747e38bce1f8a9efc37f27af1d041d34b45968a4f5a9eec16f037d4f6e5a28aeea7af4f5c5784fb9814a03aa5a2cfb9168a1a1459c4fb98cfe1a0459d40b79f7202da9ecc0fd01ee36d29ebc67d15d54f560b8804e976b2ed460b8c0b0d0a2eca9e9cdbd020e37fa1fbc16d07ed419635a9064a03f0e5c80f43fb8ba246a41fd83cd0a4211da80dc5ff0bfa1afc80d53d1a1a61bba3e7c0850f9d4f3e0d181bea79b08e41168e769d1b0b8c7464f2f859a3a4a747cf2f058e0b747474f2f9d2e0b4479752e9a0164ba29e5c52922d5447631f80d3223a1c829e4c7d5204242542718720a78f1cdc35a8dd0a7831afc191495786e22622498c39106e20e8248bc741216d23ee4ab891711f6415449853bf9572439c0188160a77716542ea938b8d621bb2845c329211545ee1e9917aa3734eec0e24917a372245a9c0c63f083e488c92252f1884616a2804c6bf201125b602c8216926324c44b681cd122d4aee31c84871c93117c3fc4e198e3e1ba437585d10df138460b880731f3d313e28a86b50e6e17946e88c4f0da1202640490be8d3f1a7c705c5b50dd1343e37a872f0e41316e05f80c700352a5e9c48c150e5e304a3e0c5b9079900a625e80290f821a223d1ca970e7e1ccc60a42198f46086402b8506925324a462d8d0f121d316e0e581cd12b124a650a8c5b125138261328d409c0f381c70881ad035e)))) (q (q (q (ReplayFast.packedGroup 6 0xdb242bc6bd0baa139a42ac5950b3e1af42f794230d61214637e914883bb16cc8e581dc908714a43a546c99d3e3a643648e9c8c93210c4a4864911e1210e421940f14b9210e8f9864983b6075c48543c58aea0f12112c649044a3a141158ea8844b089410f8f208c933b7c76082371cf108be11788430c9208fc11e8dd2908708bc6e68ebb04823b32117c22f108608a41158de4908708bc6eb82311e1108be113822f045a37723f4c6e10eab1fa43aa8e81044e08bc74347e98fd25084119823b1d851fa673a8e73047e39ea3aac21f044a2e7a385c8f711fa124c4fa467d8d72487a2cdc52700fa064a2ccc113020e387a2bfcb531452075c4d84541835a3f8a270cb13161a19f4588445d998a32a21f3c59921ad06e61c980e123ad03a60b0801b02e21fda068c0e9037203440e688be81a303a40dc819f07ce0344363885f08ba15040e688e311ca22b42b986f506d213822a0c0d107ce14e6363845f86e24c1222ed28b01d106e644083e710ee221422e885f01d20344363929d251606e41be887083731cec43d851525de1fe481087d50e1606e4883888688bb03a494583e7110a22042b280d10e7603a4363885f001a006400b80131f3a4afc33e845f1efa21e4240922f0ff21fec3ea8df501ae21e41e9845d0a721c1a22fd29d01d10f9e07480cb19ba22fa104c209125103a622f88bf08be1504431888101d20f9c31788db0282003400c815b10be16942d0839311ca37c473488b487cf117c440854110c603a4068885f0afe238c2cd88db028219f483787e90eaa22fc28e83ab075a37c481f88b509e6059435b833321920f9c0c585e1225623322cdc45f117e03442a080e90d8e21422a0c0e920aa22fc22fc0e90b36415422f44d585da0bbc26a445f8726475c066884301a21b1c428845f285e0344363874288bf117c42f83af09664aac4a1863d0a81214681f84f3072618bc45b88509087034436383931086215c45b885490af0e4c6f881a5116e169c00c82bd11561bec1ba835e90ab18bc28f88509087034442186c70c5e147c42788518756003400c81592652134a421c45f01a2217c421885103ae21fa428cdf10ac2075c43a86b70666121c8c7484381a21b1c1d583ad0b42214442a903f09e6076442184a308261044041809690ab2144430845f01a2145442f885d25de1fec7cd902d10aa213e1b8864b87260e722cdc0e901a2161c363859b0c963cda385c87911be21ea325c16f0a4637c4991462f8aee21f22cdc85f01a2117c31788c50b4e1b1c2cd86a90e8a16942d088bd118619f4325863f1f0d18be22f80d10a2a217c1d784b3255622e443b88bd118a4bbc35a87fb1f3640b445481e9247a22c22a0c0d10a2a15044648b8a8a83217c46491c108c20f4c463445f81a21b1c74d80d10e6a1cec39583a311d103a6435885f1136121c06892870a2a159c2c587f920421f543638e8d03ae224442988a123ca224c457888a81a3117c472845f0a82226c945845f0a82226c440819f0c5e1bd442f85a50b42215c39586410c72034445a816b071a1c2c41f877f01ae06ea068c45f0a82226c432885f002e004c451928901d20344427485788be21941d5885711b6225c317845f110222b41b488bf10be16942d385a10b36190447386391ed60dcc453485788be22fc432862f0e0212e4a1b94568c5f117c45f85411c7a226a2a0c45f10be16942d088bf034a41541c98b4d10c6239445a864b0c7e0e2c7a5839d06560dc4456445f8a8218bc44a845f034a217c20f85a50b4e16842cd88c511ce41541c981c310d2033428b9241227e47b222fc8650a8218bc44a885f10ce11f42b1863f0e421bd444f91d5223e0e1c1c591d7019a117c72487f911964bbc292851725a2370c42b489f88fa158c26e84e30b1644fc84a489590be227c6f888b311ae18fc1c586b911aa2254393883d107e1f64400858b09b6145c230885d1cdf033429b48d58e561cc445c83a311a9227e243885e912b157c297856510fa4aca317c54110ca18bc44a81cd10f5225643285410c5e33743178895039a221a44ac85f108a032c0e688848c5f217c44a889111422114317889e91c30e441d247218ac6107c91193c90e421fe426e858a91a7149420b48458ac6107c37a92248a8321944708541108a4a6c42348458a82005c00988d3108923860e981db03b22144460c86b20aa21da385c6390d721c822a0c8c10e1623847378cdd251215040b9852901e60eac0068019002e166c1c88b7d256e40249df8fad040240ac18786e1074939be0e6870a91c34a64385c70b10ce233c460885f10d623842948f7d21ce4adc449805b1112144c240922f0ffa1f1c2f490aa91c3075c42948c190ce217c0068019002e004c46788e11cde121c44392bd071a1ae489086f502c6144c4605121910a032c66e4e6f839a238646788670e16217c0068019002e004c43588a1256a1ae444888e10c72343c41f880103ae412c4298f7d11252386450886b10be0eac00685a50032168444f88d924661d042bc90990c8222340b08639028a39ba441c5752519219e2d3859b0b4a216e2d088e68e17217c1d785a509661684955864b0e16220c82a885b03ae219c398886890b7221439888868e1737c41d784b32556238438588b120aa075c42b470b875e12cc9558df111c2216c46290550e15) (ReplayFast.packedGroup 6 0x316401c801f1a66008466f8001008e33040c384eb09f2065c27a8d2f082e0fc44e882df089d00e600f8d3318b2008466f8001008e33040c384eb09f2065c690823d09ee0bd469c86ed0d9a26e40f789c8803f31640108cdf0002011c660818709d613e40cb8d21047a12d425984b10b7600e4641801f048e17544da85a900c60bd469c84bd1a5e01968a186211f6d018e000802119be09b40fe4047896212dc27c84eb007a0bcc0af401f99fe011c00f8d21021208f4000818700c61d5c03281ad1a4a0b1462641ad896a12dc27b84f927260af2032cd21047a00040108cdf057e0ba46268d248073008466f85bb18b2000427b84f909d600e41358d5304063fa412382e91982065c67f83251a4a01160c38309137500060108cdf0f622354660802119be01143d884b109f213ac00082ef1a7201940d68d2f097a09bc7ee81df032e27120efc0451a42008466f88f7048a329c13f8cfe835b290c022400199820004032c1851a4d00060d6821d00ca3304692812d1a4e1ec415f81e319fe0c2419e87ad0f5e1e3c3b987690556051c2c7800103bd078e0d68065008a008466f84f909d609141238c59032e112c69983f3130906b60108cdf1fba0112032c75d198101160228d211a4e06b4032822710ba33fa032c045096206b49188d2f00ca320c3d88d2b0042337c2aa855303c633040d98a35097a320469c41e38042337c6958c83008a019469381ad0f6213dc27c82ed1a4a06c442e8cff064a34da0d6cd2700ca008466f87b11a4234cc11f81ad05f2170a0d6cd211a4e34cc11f81ad00cb01146958c830f62008466f84f709d607bc122824b1a4e34cc0328cc10366078c1778d390dda1b3452741e399fe349c27b84f91a4a0c941848a4080cb34cc67f8d270042337c27b84f909d60be41768d390dda349419286cd06122e02022c7b10042337c27c84eb008a07d45cf81990ed901166418c59003e348408487b10042337c46b8d27047a2e7c17c82ed1a7234942e1802119be07ec15f85b11a6a2e2c67f85d50042337c2d88d351a4208f44d886c70cda12d425984b10b52181c31085ff22860f8c69783a90b5e078c3ab87ad00ca0cfc02283051961078e0f186370b252e7e62c8d211a4e08f46958c830f62008466f84f909d633040cb81b3030e25ea5c5c2811a4126c66909251136234d41408cfe8307060c4bd49b18baa17f246bcd21135e08f469348d58aaa154c5b647b18042337c25884b709f213ac46a87b1096212dc019816091ab34ac25b84b50aa615541b182bd06c20e4446a8c831a4e330416b81b314ad2356010919d19bd1f0627c84eb0331112e25884f509d6105c20c844b22851ec601e815f8332057a3b6c4b1096e056a3aec1af1a551c7601a8fe08b670f8c04745b18b9e1d72010c0211a4d0fce25883f2831323549c38c108043008467f85b11a4208cc2d985d50e3a1e243d88189194e0a1c69a875d896a12cc2da8ff8831317543018fd9060a092419e818918b11c7669082330b621c740f245b39a4234cc01085b319fd1c76258802d004a34bc7f58c828b8734e427b84eb1a661bb43668ac8835b320c66092c5035a49722d9c6511f9a34d21f9c3e307e20fcc697935b1a6116c615f82d505ba34ac227c1e71a7100de01b92d883cf1c7446b40219362008416a82c31a560d046924021844212c40f3878b0eba00842d985b10b5a34bc69c8d331fd648c46418c59004a011c083806500c60f8c0c385c319810bde22784aa8043079c3c5875d004234bc01682f719061f0447b8c59008e1db40898d208f83329c13f8d208edb088493842f79362079c3c18773004234bc01687c10f121db417b87b71fc92d362a9855506c50bde6958b4d1a720d0469282f7198206140d6814685ef00c417b92d8969b34ac1a08fef1a4905260c281ad097a05223e0c1e7004234bc016878b0eba08843e08c58917315442588543169900863c5875d1486320c2588021117231642028449208522e601282210f83011c7bd40219486320c01282211a621f0401a803f18b23304023810b00411f066988c830f161d743e088b91a652d3649f83c89173197469047c1896248c43e08c5907c6011c45c4a4389623faa0f3c22103ce088425885b31a5e3fac6bb8c82936334b413e8d2091ef00bc25984b701324da2474cccd030e31a246fcccb030e319a276ccc3030e31720f5c4eb09d90086111802105b6061c69481ea91af16f439145978b2a165c32148d58d8e306c39a872d182523462869062919b04ec8c948cb8a4e02147d148c99192124c24889629193258424d8c1e88db161427a846d0ab9230e4618e8f1d25231e0b9832491873cbc6d248bd86aa4a5245cc10b00c922ce09b815a9163279c457c95903aa29fa455c5650a2a46ac43c48a981322342433c73f1ba11666247886683bb00b40ee4115822a1662061c4a301850ede01683b691471444a02489f8e6a502244ac06f25d5224e2b18e40912309947f642d385a63512445c119262d21ee288937690f31cb488d46ab8cde1aaa3dec56727891b063a087bc8c031bf4360446f8c020342214c55108dd02a60548428878715d41e1486b86ea290a434d2b726c5219e28790f08fd7143c3f548658a4645a2431c51920e11c4639987108e131cc496a46c18d821c2242fc667242643ea42ec5d50492)) (q (ReplayFast.packedGroup 6 0x196056825719d609cc0d992c5204d009602380250166018c0108257015a12d4259806504e607ec30685a90bb23424234828b195d02ce1748ce680cb011c0128cc900c600842588d6d19ce06cc1778a4b08d200ac65791431f8203e42518908804b00940108095057e16c466480651ae902c601280231979018e023806305d2008404a82bf0b62042401180b30162366a059c5b1012a12c427a84eb022219746798d7500721e2c3b380b3085610bc05b8d96825b08fc67341098212333a031c02100c6333c2d881098cba334205bcfe1078e00d420c4063808e008404a82bf09ee13ac2d880631b0e366c0d980b705de35c43768d9f047e1b3452781ef147102de01180b199e2019605b935280c700842d8806303660192031c5b100c6019632e8d8880c70254011811101621d943db8763100e02b4031865d0b62183415f806519e600e40f2821f03be3452032c2bf0b8218b4380836e80c716c43068257096a12cc13981fb0b52176432e82751a29011e0968cc70042011c6ae8023012a04349da876300c616c46b14063900e0afc031935319c9018e30684b5096617042d485d904ea341a023c023012a095c0238ce5016e0afc01c8d5a808f12c427b84eb05ea356c6b380471abe007c25e86ed1ac608fc3668b7103de2e6a023c0230962450c7e0842b07c6011c05987630eb6018c630823d030e019a031c4b1246210146b1865d1ac1011e08881091ac21014630402b9afa12f46b74021804209ec13a8d168043018c096802b03c6008402382eb04f636aa010c12d0056078c12b84b5096612c40af81ed05d236242ea82470b7600842d480651b0907b6096802b02be0afc13d8095096a12cc6bc8cf71b4600e42ea87831f7e096430390a282bf008c0f18095057e07b417486511af2057c67b41ed8ca236320f1c27b1ac900ae0f185d503da00ac66941ed8366008c1b3809504ae0afc2aa855306d61ed43d987b906c60abc13d8279100e3efc3b38cb904b24ed4652858d021207b4639824519ed078e2aa836704ae154c1b182af04f609e410d8053197104b612b85550aa60a9c096836706c5077e2ec821d046a0db4631415f807202de05b878a8293176410d4131896a12cc8b7412f845633ca096c13119920254011812f025a008c04a82bf055a164412c80b70f2d04c604a82bf026205243af815f004615020afc2bf012a04c40a48783007212d42598ccb197a0bd40af87510f2a096430382750b8232fc0d6c5d90b51057e66a866d057e3fbc1548cbf060a401c13c8c9e82933efc3b9825904f2164413a82a9055a0c140968c9f200e32fa098c27b012a0afc6698d8d025a04c467b80390f063efc3b982590b220ab2098c023012a0bd46d582d3025f1e9405bc7670a8100e6012823303c900ae3288cd0804f12d425885b70e32338200fc5bb0aaa154c00f8021004e091c0f7802b1fd22db2015cd3f096213dc27c84eb032e00ac66184ed05d212f4681832513ad009e010801f000216ec01381ff007a13ac27c8197096234fc66184ed1f69009e2d885af004e0ea404a82bf0b760784256826d1a86312c6a8860900560bb469e866d04b21e4c3d087bf102a18cc15685c90b9a172c09781310bfa17fc36383e30d0e1a241da87050e0612ec01c402b9a7e350c25884f909d6065c66184ed097a06cc4c540218002007c25884f909d616c4015824703de00dc010813b097a065c0c289c48043091c000802105e6334c1468cbe8043000413d8020806f35e41468d088057007c00085b1005600dc176806384f6334a01bc01f0b6200040158037169900e6216853e806f0bcc1368cc918a208f44d7402b8cf612c427c84eb027612f40cb802b04da27140c28038805713ac27c813b032e12c417f802b036609dc51a898b006e00e613d8d78806f12c411e88e9044e0cbc62a831714d900ae27584f9032e12c46b68c6711be08f44da401f8002025415f824b005616c400f80370072011e13d8d8c807312f40138001012a12c40d98039276a1d8c3b5827b029235e201cc29f146900de25e867b004e350c0d98037016e0ee201bc5e1096213dc275842f0862352c207931115121bac3958669154d00a613d8000804315542a98b6d19a5007e2d88001003e334c13d8cc2803f00ac46a40018042337c000801f005200ae1368d408053008466f8001003e00ac69c8029007234bc6998d21096213dc2758d270dda08fc3668047006e0bcc66084bd11f62dc403f818513f9011e01085c119bd00de0108cdf0002007c0198fd4805712d425884f709d6171417a802a805300a4641810d1a4100ae35886af0e321bba014c01f1a4223dc653802b020600a2015c02119be007c019800104d6505469c80391a5e34cc25884f709d600dc6608d270dda12f416f86cd178100a60108cdf003e00cc000826b282a34e469980391a5e16ac25882bf05e60ba46938cc11a4a1b3425e802b0cda23ec014811f07da34c201ccd330042337c00f80330002348425884f709f213ac7e085c7080a34c4023826b11ee45c40ff9415194e0ba412280831a721bb40828038808f12c40108cdf1f82007c2028d310b8e34cc01980011a4213dc27c84eb1906044413690ef03fe50541748245010634e437680399a4e34941928cff0d9a0c244a7401f9a4e00e40108cdf0002007c13690ee803f) (ReplayFast.packedGroup 6 0x15cc43644318dea21b43ff442f86b646dc1b043b5885e24841da8ac6885f10bc0e581cd127910be48381d3146d10b62ba852120550fce069910c87d705bc8dc90ea87c30cb486143b9a59a4b921dac1d303b228321d4c52721bd066e23884730c6a03340cd872886f32a84799436f800e07d48c043479a1e0d0e8488660867f453c2cc433d87c20c9218bc2c3058e3ad2185d13124d2076c0e78b0e8613057445982fc86034ab40e342f98a5242ea17ac2ef25cd0bce4d98b5506662d8a175c49113190ba62ca8d2285a74dc458342ad8d1619e2155c52107990aa62ba84ce853f1484283428b9c4e041c6fb426b8a4a104a105d1a507d6142c2888a0283ff07fc4d241fd8416269a0fbc1fd03ed08de003912484630724105c1cd039623f20ffc1cd13f507f60e481cd13a507de4cc81d715d907b60ea893283cb076449a41e39d3e0b1474a41e1839625220efc1d9124906b60a2813f13c9061e0048616830b0734588418382de496c86d415f83a624320a1d157281a05340a980bb01d104f67fe85348263074450e412f839e2462096c14314f904260e88a20816f074451140b383b224da058c5b90b6e40aa04ac1c9168101960e689aa80c70764480404584e62e8a01cd067032500ae7eb902a804f37641188f10804b05748b14005800a007e1bb801e804713dc27c8322800b00ac002800100460d3417d4023857e009c01580b1004a07943c487b700463f946c14023857e009c01580b1004a07943c487b700460a146698fff1b190096015802319ee00943288cf2804b00ac0118cf7000a000401285d50502336a015c06303de1554056802b0046001400084f509ee13e401c85df28c2091496481bf021a0484022892280c7009c002800104ca26ba022c12111dd00ae002800100721754704826509ee13e4031806500562e8c17792c91a3a31d46bf8cd71ad20c94022406580c60014000889100460de46c986551b19018e0028001112200e42ea80230e361c5c0158d0d05023632015c005000200e42ea8e0904ca184c01384b5096612c44d785f725923f040158cbf249a0252015c4b10366292c4bd81850055009e0028001043a009c113822900ca09940314065804e087c1138ce680c73f6c631402780c6009c65f821d000a000425882651f6e2e8c6888d1d11220de438b8d0d1a32346a031c02719b608cc6844027800a000401385d5004b12d42598024804f009c031812d19e5018e11982371ae9011e5208a53071a283a013c0050002009c01cc4b50966184c2e085a8804f1754013823d048235d2013c5d5004e31bc11f8c62804f087400280010b2a00cc0ff84b3096e013412d801a804b184c8514023804a008c664402580460014000802712820ddc6b6802703660094002800112820ddc2d880230162018c01c8065057e0dac02387b480cb087c0974039857e00e466d901103c9018e2ec8131060500e610e925300c9009e0138367036600e403180250b620c0c09885d900cb336c11b8d1480c700940588023057e32bc8078763008f201c6bb8ce68073008c13f8cae804f009c01183771ad9009e01180050002009c6b68d09068e00e2013c0250046001400082051ada0d1c5d180210602009c6bf4025800a000401180251ada09841a38941007232bc13f8d08804b0094002800106ce09940594025800a000430c8025004635d466484b5096612dc27c84eb068635b40d9804703f607e42d485d91a1208ac13f8caf0146006c0248c63032e060a023c3430c3212d42598941195e0d3413f82ff1a1217140d64025896a12cc2e785bb0b51008e01280050002008c130801e807313dc27c80648047009400280010c3212d425980230bb216a40fb85c5209a03b2011c025000a000430c84b50966008c2d481f703f616ec01c89ae804700940028001057e011c6868cbf00c606cc01187b90ece403c65182651281011e2e78039004a001400084b3008e25044d78095016e06cc408820b148209f413f8309196a0d3465640b784fe32ca04ac27f193d011e0028265000100e6113823f1a29009600280010c32011c181802502621764127875505f6001400082bf055e0d3404a803919d632f466d8cef03660c2c51540958f121edc031827d1b063ffc66640639a1a3ffc65f404786ee0014000861909ee13e403183470602011c032cfbd06860c8a031c0050002186417d8303055e3ef4023c021004b12d425991728043093c3aa89ae803f0dc4408400580c6011c010800504ea09e413b801f08d2328a00fd24b068232d2002c025008e008427b84eb000a332c00f82ef19aa16c43768cd1047e1b3403281ef159101960d88a4e803f008412b80ad060609cc5d1801f19ad001605680250042095c15f8005060609cc0328ba300721e243db8fff1b26007e30685bd0e2e18b2002c02500c6011c01084b5096612c4177800503de07ec30685b10b52176400f81b3016e369c68a8227146a12f404a8d96816f08fc962925c803f13ac27b86ed0962364405b8d891b0a1b3411f920a800b011c177802500c6008412b84b109ee13ac0028d91016e361425e801f0dda36243668b9a816f12c404ac4492285001604a825703c20012059c39d1021001625881b3149621bc01180ad0aaa154425984b708d2043496280ab276a24244be8763024204f401990030009))) (q (q (ReplayFast.packedGroup 6 0x1d49ae490783de21a2474c5e70cdd1db61508f288ecf07fc304875f08f618b4293808107aa4b748f884128d1323ec0ec88e88c5b12442478c228c47001c9ff4371806609ca0ffc1ff154e2ab439b81ff155a262c55383710c4629b435c83930c121d7c0ed91d711f6038491e8a9c8c4737c41b8c62d03ff07fc1b8876713f5185e3b68623187907fe1b88a0113f618243af81ff1be2253c4eb41ff83fe0dc60eb837087471ae491e437186e2185c304875f237630fc1c983a30e82475c6f881b9187603345f18c3507161c4230bc6170d1118661068c6a86e3182430c837113f627fca20875f037227dc4228a0086e30dc40eb8c3c86e30dc40ae89410c32075c1c98bbf17c604fc1b489071cc20e2c61f494f8d7248f44fb81d9037223ea1b8c3710c9618624a0cdf10c3124f62a285570e3d182621581310c12188c61e89018c522e8a311c72f187d0fae1c983ea86ff0dfc2bc869b0c463862468c6e90d761ac2343c733187d182621581310c1218a45cc4609885604c4553860911a22efc82a8b37033e30f461f8687039649f447d883b107e1ea43bf8b9906e603141ce839117c605ac35c908b037650ac5b748d7872241745cc48d1a0aa2cdc0cf88d10af2426461f8c3b0d6a255c343917f17c620ec41f816b03961ea43bf88fb0a6a06ec5b780cd01ae01fc61a849f0251234682a8b37033e30f44ab8be302d60e2461f81cb20c223ec41f877f03762e6406680d7018a30d424f81268c1310ac09889fb154e23446f8839317c624040ae8bbf027e241c46b8609187e30f41b4838b1cc1235e21581310f06235a483c3731731240642788d091ef0e2c7a548d1885604c446848d7987a2a9c5df836911ad23be24c917c91d3072c59b48d798762a9c4fd815d0d5a4cf45df813f1cc910ee24c843a91a327ec3448aa691332de46e5487f8b0e4a249fc486f8a8e155c22c478b810248123b6c7370ed91d9e39b8a00826304c43c587670ebd21b60b98ade8ecf29f43b3886187224174525476794fa415450e876714da2ab44308aa90d6e1cfc28a87b910761fb48598a3500fe21b41968a5b06e24c143148a4a90db1cfc28a904f0db22a242f084a32189218682a8a1d071221fc55687370c761ee441e883f210a20040e988fb25422aac2b2904b15120204251906d218a140c2fc826b146a47c410382a1017a43fc14d485d86e6292a40ac2330ea9201e06b86b28f731cdc417478b82621e2c0e687b91be22c323ffc38b228e1efe37a87bb90721c366fa870c8f732c346078bd30ace4eb4417883f1002412c5f787d3288117162dd85c50dd91ed623c80d08f171d7c098878b039a41541c8905d15b11ece1c8929e8f63127446547af87221e960b9900915bd1e2e82a87b10f161e9482a81cd15fa41543d790550af22ce42b381d911f6145435c8899071618ec8d6847b092a121c58d8b2d0a4e4fbc96e91f08f6341543c592a120aa073457e87af96761bd435c85670716487c58d8ad903b223ec3d6c4a301024d323d2d0550e6e1e2e0e68b3c826304c43c58df10c591e863a0839e8f2f127c239478b826237c430b41c3817a42ba098c1310f161e5c3d08aab14fa159428b862d03b606941c988fb038606e40668a9d090e162c3fc913715591e860eb87978ebe1e2c4c589e513ae280435c856710c2185c0ec839311f63e940dc80c313ee447c4f74131826229f4098879583ae27923c7c639247d04c6098878386ea192a304c37507261bec2bc87410f0640da098c6090c2e04c2304c60913151e2e3c5878f1402075c556478f8e622aac0eb89fe8f171e2c4f281d714f91e2e3b9872b07451e0e3458b4a8ee71cdc2e4476d8e7a31023b4d02320951d9e0e988fa8ebf2a4c5fc8c2d039a2c9482a875e8ecb021412a43a981020ea23afc1d713e51d769b5883e8cef02a445e45338dea1ae40b5838d200a20e441d8df50f521c1c386938f239911b68968533225d0d660a980e880ab015427a855d08da3ee20d6c587057a4e3433b8358825b06b409689828eb745445d946c581a216148bc466f8d6e480218bc66f0d890b461688f351d2a0b7479f42d1862e3a7c1688f588eaf329464281208ea33bc41438e348e331bec1b147059a9e1c0c7748ec705123c6a381c7031dba09dc75c470384ea09f477a42338e0608cc62f87051e1a087c767470584425152381ce9f1d1608f41138dc918be39f211cc2331d3e3a2c11e8dc8846708e46f382331bbd08e611c87ba88e30eb41d7847101a115a62b488d08d13072459b4687871e30fa162c687058a3952343cefd058b1a1c16b82c51dfd1a1e72b82c11ca519a60e689948cc309fc75b463789624fea316c98b143a074455346198c2e2cdc0e489fa8c2f075c304c1cd1349181e93392748b9347f40e685c88bfb05b40b0418d831e4b640c645cd8022001c0b045cb8392281a2e4c1d11325170e29185908b6f40e437541df839a077a21bc48f076610da2d7c73723d916ae3a083a48b3314542c54593806635047e886e88b2315dc8778fdf28b50b3e3068ff083c70b3c0f18e4a8b1f02142c6c5f904a90b9e00491fa85bf39c417382dd05be392a173ce5f05ce3a7a2a0c529208103fe08b80ff1c0914fe2dd85fc89db17541b6817321ce3e7c23b44bb8e7a282a259d09b159112b651d872f1479113e2cf8ffa8897) (ReplayFast.packedGroup 6 0x54c1d88629083a20bc8ac8bfb107225642b880af092610d2012c9e713a6271c3a083810d82009218bcb6f17660c5c82a8adb16862efc1c0898897c711dc19b8f42977f2cfc1c08aed15fe0cb459f86b5105e20ec3f69051163a0df45df893297830e541c0839c8f2b0cc43ca4bbf85463c1218bcbb316de20445878c11182a1ad45d8831718122cb4235cdf117a90c5e6f881a50b0e1bec31b85770a4612c41bd816f182a1d2431d871f1ed6191c18b846b0a0d2ece5b789a7138e279c5cfc3810c952dbe5b788112876271a5cdcdf50d0a2e2e2b98dc696df2dbc5c58b9986e626225c5cdf1161d2dc6057894696df2dbc5b8905516822d0c5c0c7ff15fd2dc650389d90ffe28125b7cc1317aa30543ffc5730ffd2d3633f8430804b00940ff44318ae610c2596c32d16590c062c38300968b07bc12843838e92416a184c1ef07060c2256cc421093e474c56c4693a3c6078a15ac69305692cf635a917f20be42ca1acc07f21ca0d648ab49d781a20384237493fa4424dfa2fdc009127d0ffe1ff85fa856b0ad44eb4b3b8762228a184c30926752ce69ab8128966f0e1c6e1493f884a24fa596c56d028a41fa592d18706c11c8623e87208d8f1b1c9ed43178bae0c5a455c73b11552c6e37e8c5294fb0bbc96d48a38ada228a2d6c5ad1f15152e0ff8a7c878b148c1e244298a9610a257ec59f27750fee2ca83fa81df16040774aeb875647c21fbc4ff07ed1b1e3638b4495bf026c86342b18dfa0ac256cc1c302492b460a6926c955b16143619194807305bc5138038955705bc56847b5875a0ebc3da4a89a0162a22300c083105102c629085770d321afc37680b124660eac81e86010c5241ac2f68f92952714a43508155288e225c0c890d315252a763508a9c878b054c1e24a9d970a2a72554c3d504d52a8629086a127f901560d2858700a9034e31f80d2953b1a840aa8897288e406490d86e89527486c37640558d7e0152544c4b1078615d4536cfa725e1108e35e90391f4e108a317c62f034a12c42c386fb14da1e7c9194a3589624df47e743bf8d3215dc2588587034a1bec51a871f06f6183c1df4a6d8b0e15dc0d284b1207a48cc01f86990a420ab48b3860f26fa40e42d48a5b8bda1bb2525ca4b00351fde94487f6949705349634a4388e6034251ac587034a1beca014a1d89464e7a505c50700b20932011c2af20520c7c97c802304ba31b463e4a0188e240e24b6c37712d927fe5f4820716ed015683d80550a0d27f60708536867b34fc10a8eba834305bc2c38529254e0cf40d0919a93f721fc19249ef82a227ba4fbc17100d606624f9cb2723262c72156c6fb0d760ad415649ef870607e418149d787064a024e8c24909d925b60f79283213e0bea43fc50718da25b219ec16f0a521afc43f8ab9277e1f4c25b813706790d6e153825706b527261038ee2938b37c422e45dda01605cc1578835064a006c1b6825b0bba518c1b149b9a322130a4dac5e907f126ce313926a900f120c40349b19f36464a4d2c06d04991c6e38d874a92f738e481a8ee681a7034c9f248e18a22269a46dc555037d235e2a481be90db03848674007800e07c403b9180906f038441b48618bd2199a22dc63d08b521762fa85a8904b124433247d78fae039400d47af81c241ea30bc1ff0c2e302a3cac207211242ca344d0ed04a9185e0ff8c0f0e663024098851523da1fe481081cd161a1ee46f88bd28c1307fc3ca853583fe302222bc377267d0d1e10f8ea083ff07fc1a3845720aa287222bc45706ea4f5c1a38aa7155a1cdc304875f0922158c55485150b161fe48108535105e29b229ac34710c1115e1a38aab0c121d7c22b8aad0e5e185c47d8493104a14d45364617868e2aac22b8aad0dea1cbc0ff85290c121d7c2b78aa7108a2a743d78a6d071a14cc35c8a5b243e250430b8a888a6b418441e880f2345115e982885d068f115c0ff9055068e14d459e860906ea1d7c3448afd10da4f5c59c486d8a2a16bc3b3c7f90d3f40843dc46898f660d1a343c5270c2f020496145398bce495a1a3c4572882115c30b81ff20aa18243af8571068e14e429a8b3b15d62bf41b487ff167918b631d8d0e8a7318243af81ff08ae0d1c1c8886d11c114d60e68456868f185c82a857112ae073459d8afd09222cf442286f50c761ae41c58b2d243e0d1c58d83a98bc20ea222bc1ff20aa1a2429c81ff20aa2cdc3168be3033e18243af8457177e30fc82a8b37071a05ac0cf8375224630d429a93d7187514d635c9055166e0e340b58687065a20bc41d883f0fda1dfc82881bb1846033404084a10251115e0ff8c3f0c1214d4174c5290e82491c22b90b705d21a7c3c584f08a6b07fc4a088db106a415459b838d02d618243af9123186a2de435c8c3b0d0e20bc41d883f0fda1ea43bf853503762dbc03f81290ece128461192f30bca1034368827f0cf62e6418a82a7250518b61c8929f0a7330f429c81ff11ae4154304875f0ae2185c59b8c3f17c614cc5df4539987a185c0ff853911ae14a4304875f20aa2cdc61f8be3033e41841c7816b107a20fc0e5863b101e1dfc47d81bb173203344838b6f0542199423d90a50c59235e29c88258f5e07fa318d34b025114e646b86090a721ab461e8c3b17c62efc4128369065a18c47a345398a7230ea470c74311c1253e40085ae9283)) (q (ReplayFast.packedGroup 6 0xecc5f84915982a0e345ea48af8546243a3d7c63b0f5d21a691c8c21091e30aa42ec48f12cd20ae06780d71229209e9b2898e8f7728842f28a168f5f18f455247a58ade38ea0fec63b132507b60f681fc8e1b328458446db957e0cc457a460f96f22ce22f5c02f22691716264860e83db07240f644f383922d0a101c5c5040511b64b5887e88974d848a541198232093221ac1cb12e10cfe4b8905503962d0213ec52321de3f7ca0c41438df60e4c8e4903f169613cc34891dc81d7127c210915b099d032e4cc87e71355009607581c901d611b406580251742271c0a181730d7e0e44193852921ce1e9436089cb04fa2e2c33d89d10dd909f6415902124f9050e065846d004a2dec5d080eb16fe4a8421a89ca804b11b45cc846d06e6032c0128bc7174e0e9c3a0882f178a20e42b986f50e19009623680cb01d6050c012827d06e60e9c3a08529067e07fc36d85eb17ce49f4342844a8db7455c3cd914a8bd720bc30c883917362dd219fc373074e1d0419f8be70ae61bd43dd927c867f09f41b983a70e820e3c294819f02d60cfc8ab807f229605340b8882f107e1dfc0dd80cd06b311bc866433f8c3210d45ba427d86e6072c4a683a70e8210d44b8402581d611b40658143004a276421a8a0482870dcc50388e517d214a413e85f502862ddca09915710d205b4173803d01d109f65f4816b11ca0dcc0cf85f5073a0e1c0a18b77282601fc1ac816d02e202ec866812b01b611ec61c91230c7a30cc8bd91151851050e1948142819711b407580cb1742271c5ce8b7b04fa0e44a1c8cb71722146419f92b70a460e740ff83750fce272a19fc519135e20c42f589cb06ea2f8c4d7427d973a1ad44538b7b16fe0e341968b2d169a07fc4e585230b220dd40e589451e0a0a844d7807f06b2003c8c041e1867e464a065c46d01d6032c0ff8b990ada067c0f0827d14062f0c5f28c45028a05ac1c686b90c3245fc5648839107e1dd43bf87ae84fb07841b9856d033e462c287827d06fa0e741c386db178e2e9c0b58b3d22fe2d4c41c883f22ae1dd43bf813b0f5f06d40dd80ad28551b6e8c5856d028a2cb434087eb0bca2f720f0c1e109db072c4b741e1a316078459683b98396253213ec9d3165a27620a1c2a11e09032e23680eb09da2e6413e819f03964f0c065838f07722f0c5d3894902d60df44178bb9107e14643bf8b3d02850ee61c780cb0db62f944b7816b105e186441f8ac90efe0d6403f81bb001e00541dc46db81961ad41c785230db625348bf837d10762f743f685190bca218c3688b570cf60d64314945b0012459a36dc38f06e60cb436d8f04814b029431b46db82d620bc41d883f0f521dfc9d9827f0375050e0dd8b53019a050a13ecb99188a2f1c1b9819f17d2462c0b5832d0712072c4b9837d1852414440d87770f4e06ec13e83128beb072c4b944ed88da03ac0cf8a0704622e6450189d313b20cb41c6816b0d6a20bc30c883b107e26dc3f6877f20a206ec4f880cd01ae476425089f888db03ac40889e70bea1b6c294846d036e0dec3d786bf02e624a49df8ab9256e41b425b813716c22fc419289fb0bd213b46c547af8db62ec42948c15036e2f54494861916c2504c8ab879b82da05840f888688db711b460a903d02a61a6491988bf176202c43148bd50c4a187c8b3903920262d8430cc6b9105e1eac84545f581d60824608446d98261d1c60a8bb10412304421a8bd50a8219ec5c5882b2042209a21ac5730a6508260db8208872b12c456f427d84fe3c120eac32d0db505265758412827f05148c940eb81d60e5413e813f15da2dec5e38bc107022e9c0a4843503023d24a0d8333178505265d3874117860ccc1c0885c827f03ac1ca827d08da2b6c1c0898907022bfc1958f4916860e043a08b3f15fe0cac09f818103aa397449982370a3a2bfc35c93e9105e18ec563883b1e8a1fb40a4932f0db22c742f0930e88db37c4075839504fa2e7c5d08b7f06560dd41c9879b16fd10d60c0846c84fb2ec4408839501d62c3c21a85f50c320cac5ea827d0f5e300213ec32b17aa305419a8b610302057409f863f06f60e5c13e46198bea06040ae813f06f639722fac619066a0ce41958b6118222f54290903d24661a6435f90150bea18a483546198aee060437d81a506f63d243a485210d32477c31483632432230a21ac8af01d50e5621a83950c322bb247bcfa716491866325837316f50e5607584350c32272c5a08c4711ee0e5482e48f797ce0cac1b9885d87261e6e1c58f408c3303ac21a879b0c322b6a3ffc83b0f521fca30ccb4317322e0213ece611cae398c13b827d1ca21864726479b8f3611ac0ea89451be22dfc19583930372191c31d88f68f3711ac5d0446d83fe05740a08e6688d70dcc325443598262c3c60a87ff08d50ae624182b8862f04cc8ee42b98a361ae431c83d308d903ae5b78317004a03aca1d82998e824a5a075c31716de00942948811161e22fc0b7829917aa02c40d086bf0b0e305445f86fb034a0dec83d83971be60d84193879b0572096c12e80530c7603ac6c68aad10fe375442e429982de305445f81a506f60e2c21a863b105e20f48429103019a0a6412b8719053a2d84a29835d204a0de401881370fad0a7615093b885330a7414c820705462d84a298958886b069437d8587117e40f49198637029a) (q (ReplayFast.packedGroup 6 0x9e1328fb6801b009c0068089074e014c1488ca50f4643a44e2400d98360e9c54b8027008a0924047800d05f1023e01380450492022408e840e808b022404e931f0f1a009c1068255011e0e9c62182cf0172011417b8098813b0e9c54b8027048e023c1d38abf01920462047c089013a4c7c013820d04aa0e9c62182cf011e02e654b861311ce169c5c5409d804e091c7e682f8811f011408d80988113205c60d8027013a0134111808906da1e1c14885a1011d0226013809d009a09245e08245044602242ed80b90f1a086a044c09d004e0924111800d01121ed46218245008a0804309822920723a92044c223074e0462006c04d04922f0437482450c1a17642f58dd50f1a0034044409d8446009c1d3846f02320d1c04e80f68453140425584a90c3a10fc80e8478811f310c1149039011d088e1d3822d185a2a5c3d185930ea2184c3da80271886088c81c824309ce321483d845c8447310c3da85d50bfe1494111861f1745164e7e68026845b205c013846f068e08b404ec09d0ea108b6013846f068e0e9c3a886130f4608b42ea82f8868f18342ec85970527113c2d4422d8452092409042299baa1ba2017c35d08b9009e1a3840f074e2a5c1a3802704a6093c60d86e90d3600bc03b874f023a08b2017cc1b004e00bc30682cf0c86175c1148253049e1bbc27380330a4a449a114c02f059e009c1278229005e0b3c0138c1b04a6093c30686430bae3a9485b85930c5212ac20742239baa16da046c915161d013e046804e804f0e9c111802f152e30b414982cf004d0a4e61682cf0525103e207865f0cb23c422abc6f90cf23e4a207cf0f0cb63d821fdcc1d10d10d1e167802e8453224411640278b8242dc0134223805e494425982930b821ce401390590f4508061148223068d009e1498027006608021d7c5210d1a1b9a1d6c3ad075e290a114c2291c050d1e71c80fb1e1d00be01782f8845338740828e2482334e844ac40c984520d1c08c402f805e03241328ba28483102c01a85ff117248d41fd40c9874e0322111c11101f2390a064c2230b6a00bc30987a3152e2e8c31485df019217e42f78099094a047412040c98bbe088c54b8ba30c5200bc13487a30b6a30b46388099081e129408e85ff0d7a174c23c85450aa2155c38f86e5214e48d470380c88bbf088c54b8ba30c5250d404c4223874e088a2d3c5a711cd088e111824d18590d1e086822885f31954326428d92ee1cdc61142418f6a1be46ea90390e3e1bac2a28bf8805f0e9c017421f806630f2046c1db116100be54b8c1b005e1704046821f00661ba434d868b1fa2187c42d85de843f023401382531859009e01382411d79023660d802f045a2e8c314808d049617e410f82f9094a03841468c3f07310be60178c1b1746023412585f9043e09bc095421f8c5212ac04c408d9746187c017822d1836170417c821f00660d1c98a811d011a1a6c23885b685f32e8c30f8629045a306c01785c1043e00cc98a92f5286a280417c421f843e30b255fd0b723391936789864d1e2125d66058d428cab195432d8f668483009c1208dce8233044c6dc40fda37e280a017c02f008a03f408c822c8ca725d455f402f874e00ba04cc653013100be017890192022a5a329c6530cbe3c4a04ccf0f0caa3d8a017c0fd008a08b404c802e92ef25dc39e8c2281fb0e9c07e4c438b7a382a504c73f141125d639b873f12e9308e4b9872f12e12afe8de896e81fb30b4022822301fa0d1e024822c81fb0a4c1118abf068e197c07e8ebc868f3c3c1a38ed2973716ec4bdcc231a9d1d463a8897a8bb717542ed88571d4a02e2121cb9b1e223c141218dd8988317348a94c238baa0a4402c8c22987f439c22e4c3d811a1bba5e0d0e910ae086a5dfc3bb1f6509e60eb88f4845308a46ec404fa02e22c2025c04b009d08b613c941c845700cc9734229820e387207ec0fd1d05087e10f822c804f009c11582291bd508b675e8bbf1b9d087e10f8dd9045a3c1210fc229178103f6110821f1e0903de07b8e0301fa36e261dcfd70d4a450a096c12d139d30d64ad895f0e6a2562616cb610e6e2d9a611c0572035023e42b86ef0a4a023a25dc4bb140a1cbc50347398e723124622872f18851ce6399873f0e72311a46fc8df1ad9232624c88c88447088ca0f8ec88447308c11193cd1d2d308e6e282211bc130862c3830a85270a4c6108f4304423a8a610d20705250a7e8a8833513d103de07b81071b7d0a3e258829e851b0a341478ed705123bc2146ceef1eb60a3476842939daa39dc11d8ec8851f0a4c1478eb6819329fc39b8a84805f00bc0644c1f8d1a3702017c02f0499306e1d387a2902f0e9c54b46618b76205a0e3d109038d09e613c8e3504ea38c213cc2790cc117ae12785d9277902e62f58254816b05f41924003816a000c05c4c0b800a32325fcc4ef08f12f8e2c284671179177e6ea90390dde13bc2ef4241848208a476a4bc1844e37825dfc23d1d912ece6c88d85097a332a5cdcb9b1bd608f47a14b9b848208fc6f047518ea209ec13c8e4487970f8c1e54b8b9baa21425c0c2751de52dbe32b82cf1ed52d36723827f1db12d2e78a8f650cba3da2592c2791de5100e2018fc295bf19447b44ac9a42647b255fc02f023e33e24b0c49b092212544b049fb97aa081c5b049d185422d824b5cbfb1812) (ReplayFast.packedGroup 6 0x18c294816f28a6068429b8dc313fa496c30480cd070e191c3a6846116ce08a44e444618c8e018c0b78a270c921d1c9c4863b0d721c9c771883d0fb2211426d850b0b123e042309285127e2ffa422c6b90c9218ec031816f144e4e242b391ad0f8a020449f820716be2d443f38b648e9b19249c480630ace2f645ed8bd104522114463874d179e445409847d783b2018c324861b0e8e2a749c4856711f625744af850b203e252c35c88350dea21240b7838b02c64094881848702a21f5c4aa461b8a52275c30d48f987660a841038ebe91e71f4c4ad48f191e223ea44bc1550d42225ca238fc3060523c64a382871295236e5d6828717a1011624d80448fef1b7c865474d96aa2f34150870ba09612542f4874c834305bc51385870fee4a240d04649a0aa018a317c24f0dc2230a309c1b11c5918262c38ca511b608522d5cf391fae00f48fc442f835e06c470741b98d7a4382031c1b904f2075c0314175834a05d4884838384b610ba031c06303721cdc30442a989620aa2031c1b90c2607646f885ab098a069403186fb03720e0c2c3856711e223fc4798515050e07fc31b838b0c7646b4385848711f116ae1c985ab00c718bc0dc80628c5f07643178df106d206e447989030ace1efa317c1b90706192226cc51507c1092633f82488373075c0dc446989422aa20dcc1b9131627b41c189cf0ace18ec26c897b13aa20bc41c883d107e06946fa87d9100211a482585090a2a277c4f4862f13d615dc9d3869913c247744f192ae8c5f0da46e382850cf6489a26cc9c503731e0c0dc44bb892a179490041b98c5e0e4c8da8df10372075c32384bb137627341c584d88c5f075c235872b0ace37c41c981b91376191c4e589cd0c76270c35c838b108a121c88f8f6f1382128c4df438383ae0e0a23cc73717f90e0e1c1884f13150e0e0eb884f08f218bc0f4838312f518be42789eb13da213c23c89e90a2a159c4e289d50716441c41f880108d111e6427862f08f209e2317d01f109e18bc4bd48598542203c3af4479909e27ac2b38a01203e27544f686a110b21ae437a838b243e277c913884508f12806427901f12f5278e06680e12386278a23cc9e3112a11e2234d04b08d126e64eb884893171cdc4f6497b8ace27544f689e50f721ae431d838b0a1625ea3dfc7bf0f7125ee41f91ad100212542344977909e204248ec1f5060523d633d813b0605239e1238b9a853f087414f48c9803e43d2463c7372895088e1998222917303cc464404f81e6013a448c01f00490e6e1cd8f0490fb007c98648698a4a287242fc01f249d216e0ff8b0c875f1aec1d745c3a0a6170a42ac6bb183d209600f9028902f007c6474385803e3f1217fc01f05fd0c0e00f830285fb007c17e42fb803e0bea1bbc01f0709079e00f81e680470ddc01140e981d2056202ac17b00a9205643e9158884713dc211437f8e820dfa3fbc1730fed0636018818c8f6b1af457e47a5803e45da069c38b01a51e4642a915c8f1b2c6c38786ec8f0f0e2c59e458d83de020c2c6475f8e7a20923a8d08705391d3e28a8b3c801b1cac006473988ee33d2396c50b0a2e262a373c737162911a68f684688b6f02cc2db465f83962bfa32dc3b915fd19560b99008811f4d7400d40538dea1cc46e18df1070e023c12181d910722a04029854a8c9b2fcc2408c0286df264c0e88a2480ef01dc1b7408f811e256a322c81518ae08e230ec61d039a074c48f461d944a076449c46138c26075c0ed891e8c27264c304c1d91205180e57f85df83922762234c9e108d2277a2edc1cd13590bae17589868b6f288c0e9891c8b4f142c6444593a6da04c22b7c4b10a4221fa280c0cd053911e681992dd0a8a2a82234c1d90b1623d4243904913c510c6243863d10bd103e150832f21810ffe3508521103d02de7f981db03ae2412032c0b700ca264205bc1d7016d0ef60eb81d10b16125450b4279809e09e4487436d839a2c4a1a3c4af0ad61f3218ecdf112510c6ea168a0e8167073405941e5839a079217cc1d9124d0a460ed8a4c850f1adc59642858e5e1e92096c4b9028204b2128c6bf118d092639684308487441c8a38bd681ef15ac07b422da02617e437892a282272e947c7410d83022e4c1978bd68207040c9ec93d28207044c081810d1b6508a631d945e820f041c08681131b6d041e6eb81071c35014e6fa805284471adc86a4201877a09aa08cc38d065a436207bc56f0ebd03262b589b8817304140888db2813b042c6ff409997260bca047c95d11f61bd48838ded00a50226304854a80a715ac99a40458922254a017c02f001a3c5402280891db2494c7b58adf001a011401780891db2014c1484089808a003478a80891ed219743288f6508d23daa044c00d1e2a01140448b6f1ec902260068098808b003478a8e47011e01147b4865101123daa022c02f0b6a023c0068d931b2a25ea017c045005e00345a54045801a00bc7b28b6f1e2900be022800d1e2a02749258f6b15be0034022809d24963dac78a83a71b2a364c2da85d50c060a147ae831d06360e5c01783fe813b01140068f151db202741288b8101463fda04ec00d1db2011404ccf1501320a047b540998c1a173c322408f801a2d3478a4045801a391c78a8045050e3daa022c00d1c8e011476c800d01131e445928f14808b003478a827f1c8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c49b8741213224c42bc8927125a090c8f64467807224e4285806306fe118e01c89270d721bd42b3863b071620bc8d6921f107a121c248892b210a24bc4968dcb208a03348038923053a248404292d286ff0e4432a40e3839a038a0e2c5290389038e01c80e30e7a0dfc294873709c90dfe01c877281c707fc28580390ace255c231852901c6119c1bf84e5914207145a4437f8d7214a44fb93e1128218ec1c591ad08f6121c248849507c2006c1bf808125ba13c49238b3286ff2c841bf8b1688cf14a4581888f0389038e29489f727c200e4071846715c2228400f8907259a2b2c1098207099f0a8470a81b11d7911c6825858b1646121c96e8b3488cf1ae437a89f71282142c01c85670c760e2c41791ad243e20f423d8487210a0f84233890700362ce406680db053a2b12233cad326e62b5a071c50b00722c1437a863b08ce038c39244678072159c41f880123da412c5678af90f5a2bda231c46312ae07fc28580390ace075c4d689ab13361ae484c863b071615e48d684911341118e4ab81ff0a1600e40eb85c913361bd435c81d70072159c31d838b105e46b490f883d090e12444cf9085008a26848888dcb0a022652214cf39045606421bcc999050e266a180c0391a150ba62f383311ea908062f3876c838b0dfc174411b95ce0a1c57b40e3870e22da05ac47b243e121c5738ae90102023e1ea92dd0291002e29489f7256e4efc35f8ab9002a002c00c8137016a1ed410b40638072075c4764055a08a21a432140538d061c1a022c03903ae07344d1404382a2247201cc1d9008619243a487a300723064462806312be1f5c29b8aab1be2301c3238229181e2f6c2438f81050e047408d8bb71c5a007c0d8802e808707640318529007205bc324895f0fae37c4a29860917b62d9c103864704520a84762403980c6192401c808f0086076439583bf186a3a6c555404383b2038a01cc1d9007212c403183790a4e06940b786490b0e159c02986fb0aee18dc0218429085601543a4846312b6011431d85150d6a08041c381c506023e0423384a688c715dc021808121ca205202ac5770df626e4258816f207a053440a805512960e8c2728954885326e44068aab12a500e60ec803886f307641bc43e18b421694321847086f3069432480630b0e0de44fe89b912a24cb431d808f00720f8437d894b055218dc83d856f095610a4230c7491f010de601c80530aee1bec0318523096219243e28379246640f401f814d102a254402a846086f3148c25880d102de161c3a48aab24062544254895b26424c22071c7370073018c01c80e308c627f41bc44638c92256c6f888f086f3018c3e9864900c6159c29b8dc31be203341c385890c9a236c9218ba9050e2f32071c08f0c92018c2b381a50df60de44fe89b911f6142c23180e31be2252c35c838b04030114072c63b2359038e1ea8579093a372c26780e501c612dc00d807d0401118e03189fd0c9225446f8846187c2252a1bcc08f0072118c324895511f618fc1bc895308fa0e8c724944512950de632489550c7e23ec4a3814500c6159c2bc837912961ae423043798df614a483d805506f2191c669446380c61924a2981a10a6e370c06683870b12231c5e88b5d03d318ec3a8882e8073023c324806302de164c0f48835007227f44dc895b12960f844a8846302a213968f5910288c714540f489fd12960e2c0b79341167a24ea01cc063011e164c38086490ace00e43e9895b2272255435a846080730344031883503d2069432485670c9a00e435a81510306255488f89508073018c41a81e90c92159c32686b50072139488f80d108c513965f68beb07462f3201cc5670c9207a432686b50df6018c2bc8039223e034441a846382de2554513934280731ad40688835034a25445f68bcd0a6e00e41c5863f22ae03340f58727268e2d6c20e883b040e118c3d484e48c9b2f5c601940b17e5164e04787010c92018c0b785670c36212489c901f106a142c4a586b907c2254423089550c760e2c8d680451b9647ac0a8902488c3142c4638639090e0334a2491ac87c3159c82582438ff24084417408f83b2014e324806300a6023c4628aab12bd023e029864908c21d140c480631372023c555895b12ba14542c989550486251c1f08df11295090e32480630a4612c40b78587003e05549a0893b0486252c10a82071db206bc72742438a4612c40b7907b072e2ab412145938c92256c31f84871155023e32489b900c6014c2308aab12b6023c4ae42439fb2424a047d32d0c7622aa029c64908c20624031816f1372014c60c895f181e06945138df124b62f6c1438bb7106a419c04740538c92018c2c980530c92018c2c482430fa62572121c64900c6090c41c8f9b1bea19322c4c6491be21622326c6f50c92211403145938c92018c2c9805393fa2574324806313fa256c47d864900c6014c6e181af070e4c0a2c9c6490ace164c60b8bf50fba30122c9c64900c61bd4121883f0c9a20045f785932455090e6e18df1070e090a326c839107e3e6c6fa880121f6415c3264845a0ae23ca3ebc9fd12bd1d36246922a8adf14a40b7858720f61afc1cb8ad101ca038c193801b0ade054c9fa458997a604c41d18bfe88c3076432493890fae159c4dc846112ba257c4a383691be21efc4a54461834a1f5c32487472712) (ReplayFast.packedGroup 6 0xe961d283670e56224221ac43516811fae1b388908fbb0cdc98d47c5926e0da4492402b885200aa276c7c5039a13b23ebca130f0e28923e2c91b03a62aba3d5c2a10ea51e865a0804514451e365a1804514491a0e02285f481fb26dc50180fd0d051dce30f8f9320724ea23a2c745146d1db628b851d155d1d461038a74821304244c7474f95621cbc559474595662ac45378471131915262ac854904de11621fdca5d143e0fec559473f83a2124450c470b92fe26044bc861913251a0e503878713b112ce0ff84b30d0601140978b728dab11cc23a83db18d51b4e8e8897e80f301e4090812b0942473a363c985054207f438546a78f0e2bfa344c62910c91a1601f91668d0728a451b8a3914624b8c5174681872602da07eca0901f9195630e8ab28ca742a436c44ad947a283451d8a29145612b4299464d8e6620ba318c99906d226aa304c905121a0e3448f4383835200541c1437186e24e622d2c38f124d164e82a846706d22d4c5d384710e5646d2231c4630af116264c0898f07161d3a2bcc00d004915be2e58b42875b05ac1c6903b20c108c61188a2512f213145114231875a1724118850183a22602272c979098b284c238d37507161eac8a3423182d61ffc830417d804a08c40be802488cf28141b489d288c7311c1b48bc688630eb451143ff87722d4a1fdc61914dd0ee61b48024875b07444c8401792920da44b8400f96e6011451c4009802e003c00492e8875311ec9a683fa825f2d4c5ab8287146d02de09780b684632bb41b48b4083db0da40fb412f9b1e08c4097898c82fb05f40fb415f82be0ee4537415f839a057a09ec515027a42ca05bc0b703da287a1bcc9d9039a260218fc31f156a1cdc557431f8e7e1ccc55943018cf6313a158d18b134e2bfc5a18169071620bc41d87ed0f524734295421b8392067c50189d9140e27d44ee917f02d6072c891883b11fa27e43f686d50da6414428485e113e2020c86f417d86d234120abc369001905260aa85230d42225c0a493410a0a404a0a4c30302920bfa08fc88b023e0eb4966405984e6097431540578dbe175410d805700b20a3a0a4c2ed22d5008e157831f0046004c98e4023904a097412d82af0562008c17d82fd02ae053c3538fc88047209412d881703f207ec0be802282370e44157831f102e12c435083ff11ce0bf2075c0eb1359032e9fb93b6816b40e43c6404583b20112031c63b0e49011606580b5008a07fc0e68039124a24d40318287124e2e6449140cb839a07fc0228039016a24940a289390a16159c23387e7126e0dd43a087a1124e1ae41d0850b070e45fc31d8839235a3e6c24884c322ea24b205ac0b524f202d401c81cd0e7a1cdc5a440b5839a02d402281ff0072159c065830106f205140a48681050e43e45828487092a1ad457d811b07521faa0a4c0390ace2c042858b470d7218ec1c591ad08f6121c24a8b31163e4b741ea80810a4e05221bcc1ff008a02d406583010a1600e42b3888d15de47a41bc837515e610c455d807f22ae0b9c2e6839d23020e1c31d803d235a006c24a816d20da046a218c039098a2b8a1bcc03923d22bbc0ff83010ace1b1c433811b06fa2b32180c03903ae0de44d440cb87224a7c0658cb7173202d402281ff0a1600e42b386c7060205142618f9b0ff60f3c3f38ae0879f412c590430180722b32065c0b50f66032a135c03903ed032e022815d03fe00e435681d7133226ac8b08373132d02d6950804503fe142c01c85670602032c05a8af3169205141b4868511b902d629480390ace02d45788b03028a1ae4285863b071620bc8d6883908f6121c24a8f9b16662c84266808107aa0ec413540b58a1600e42b387e70dea2b8c35c863b071602d48d64301808a07fc00580cb8a1600e40eb80cb0b91018e49a87351271011607180450ca607340228063007224e2031c04501c607fc0e6806281cf0544180819080c7142c01c8567126a1ad40318957124e1e1c49080e7079d07d60fa807b0d12010a073c8470c760e2c8d6847b090e124424a892f125a24ac2c28579208a372c9f38e111196113c2cb80e7014213e42f88a6c879f00e42318936808b038c02283cf0072073439f8b46879f011407181cd0862007c0ff8039079e455c09d930508e22c8c1be8ae088e32e0c595862915c10f3e21888351282255c0ff850b0072159c2728b050d6e228456590b30662179c41192010976200423d8b2308e22bac1e744e580722d1a218c039238d011639b81cd00890c06019803106050116071895703fe00e42b38045106a0c04285894108621ae426289410a16139403f88b7070e140431d91ad08f6121c24a81290c622de400d8e111631140600985a101a20f842508fb089cb2d64444863b235a121c2488495158a2b0c44c8ac0898b142c3c344318d72227431d838b235a121c248849516622ca444c8b1e860325042858b01111e1ad431d8301157a01fc45b8387235a11ec243812916f22bea180c88f0bce0a84218870b15f62bdc5bc82439b961a1a022c1ff01c6090c4ab83010a160112075c82f1335011601c81d71352131401c81d71336214c37d85670c760e2c59e91ad132a121c248849500ee01144d0899f25ba22542bc801b096e03aa121c0e30e02117a071c03901c6090c0e684678e6e24e2121c0e303fe073428580391272)) (q (ReplayFast.packedGroup 6 0x149430481b91af5015625183e1018a01bc8059399115209741aa801b24ee03c425b879f00a9057e041881c827b22e44b0885d12c5041e2f78252819f1cac94b409f8aee44ca00bc0170e5604f2015c5230055005e00b838127ae005c1c0864b02be027c59f8b99016e071c0af80cf013e005c57f889b0d6a1bec163843b22fe2c7441d8e110fda1ea43ca8ac727ce02140b68191230207c40f78aed02c20cb42bb83f7020d071e0af809f1685067635a8515240214bc847415f82be1874067809f033a071c04f80170a2a126c1c081d903ca0e7450683870876285c0ed918512f1079631d86b503ca255c50841e58bce1f8c19b8652833b1874067809f038e027c05b819d05461ad428a849b07161e1c1c1840d113e1fd429785670ac6285c88e85e1141a28643d88a1a838f0794510419d83b2284a067c09f019e24cc0afcb9f002d033e00b8381019e0e9a09ed297002d033e5cc80cf013e005c1c0864b126a24141f585150d6a18ec0228567235a1254248892b222624b2067c09f12e624e4324891e813f005c14c80170702262400b81b71d1a04f405b81cb09da057c0e9816b058e2acc067843b105e07a4545883f076a4f9c0428e110efe13fc0b68191230206ec37d803d03de067400d92b9038e18dc196809f020d04f600b81b7070204f41ce86fb070e3a341da80b709da057c0b58629074225cc48c8967105e067c41c883b107e448c7cd87c70f521dfc4b481bb0b0a0b0415a905303de07fc0f0861f12c617dc3b242c1923225cc4a482c10af20cb40ff81b1276615dc2918205072a106a1d0c1b70c3a073428a87b9088a244a09ec4ed02be04f419883a112e5136618c887e88d7096c0554445929e20fa21ac2a30c761d7a1f9c63b0ac60e6e24891ac8707126c072435f819a07a21adc23f1bf10bde3ee8bc306522f9200bc0170d02417200bc01720aa16dc21a8ab085773414558428d849e1ed49de42598b3e17bc35e938a83bf29840228bc4838f02149f385fd0321066e2f7939682eb234437741579f4e402c00d835f057623da059c0712861014e8058fa904b6292a00bcb9906e6192c05b8053002e07bc0ab81df01662a4c2c781ff02ea0a340e5825882eb0d6c0ba865f058e451c41e880f03962c7431d82a3093219920bac57306e60d6c37a8581095e07bc4a6893307d6258c35c819f02d649f4286839d1072457c7cd87cd07a20f4c4b6841d12d20d340cd82f704e5005e0ab80b306e6077c2bc801708c6014c1b9857906d222b45d382a30c160e2c31d8587034a41541c98f190706351c2cb844f11ee17bc2ec85eb04a607c40ba81c70372449a0abc37303be02cc02980450962055c04981ef15261a849418303073a0d341a7835104e6111431192fb23024ef42fc911882af0dcc059839b02ae2f2a1f5c38b0b490e6e05980390ae607340ec861d124e1f143df41df88be077a1adc5f51685077e5cc837301660e9c1ce872b0726077c1cd802483bf0dcc1ce83930166077c0e681d90c3a079426c892686272bb41438afe858325344a4828712dd0a6e5cc8a6e839f0c0c09b82fc81672e64235805306b6195437a80b3143e284c482856509361ae43dc838b054618ec90f91ad107a22ac05b8a1709b6203c51080850bf20fcc95290c50bb6286a059c6551d1a0d6c029838f278602cc0e98a6f0c7605ac8a380cf039e0a8c41e883f131a4214407877f208e0a6c95281bb04ae081454a853106e614cc52e883503de4b4c139807118b502ce32a838f0dea0d6c48c890d07d615940b586b9228e23ac90f8839107624446fa87a9010a163c2fc81ef04a6242c1028313062a0b04059433d85420cf20dcc5250371196e35e8525272918ce2cb81fb1e163b141108e888c170da48ff446788ce15e22f1c3a513b1176e24e8a1886b71d3c1ad8737156d164e2ed8a0687d724140e88918874b0cc41d0c207105e0e2c3c3940710750cfe01c866885f30e941ce42c787164c645a141e9871607a214ec74f0e89014e1b980530d020e72029c05320aa0ed206ad2d70f3a4f8a059c2c70e11014e5cc8053053a0cfc32480b280a70dcc9e1829d05f2014c06a8a93051a072c82a82598e5e1e3206ac72f08c5014e17c93c3053a0fac549805303fd034e1d38ebd074206c41378e1480a70fac54990550cb60a841ce838700a62d0c49991470c76081c41e9085101e034c14d9145165e03345938dcb163a17a44774053854215cc2c1819f02d61a0c37a86b9228e20e441d883d107e072c6fa83470f524214407877f1096213402981bb0c76081c06a8297062a182c12c87930cc61c1c2f1866d0c650fae23185790b260e6e1b491ff002d0be69e1829d008a2a4c324839b02be0be21cdc649073a0e9c0e681d9124a1f1419482a107350a769e1829d156222141f585b6853b0a749e146098fee4fc21d0c7e905f90d6e39e874e853b0dcc82a835b070e195414e87310e9d0a7637a829d0c12287c3f98a12853b1bd41508905121a246435c90610aca18ec90f883d12224214407829d0ebe03344158dcb12250d6e82a83a10e56195437a835b0c12287c509838b0fe7159424d80630d72058c41d84df0a161ea43f981ff06522a4c5084609871e033c31d927d107a42149f2815e86b70a84482890d0c1205ac10386b920c218ec41d883d0f52421418a835b052d) (ReplayFast.packedGroup 6 0x9cc0fd82ed1f520ed43d692fa80ab07fc1ce8391074e1cac02a8ab31562287c52e8a6f0ad614ca02ac1ff095e005c1ce8391070e4c141d3872b0afa1584285805503be1e8455b8a730d721ee40b586190c7620ec51d91ad09d201fc23d849507a24fb4547405583fe142c2b084af002e0e741c8801502760e1c98283a70e56015407b857b00b20e540bf811f228e457c41c8f9b099a51641f2405985ce14a40408aeb051a41b4951816d0be616ac8fa805881ef005c1d3872b260a005409d81ff00aa142c17384af073a0e4429489f7070e03143d6817f08f604ac093807f06e249dc078825d01ee0f4408f915f0729047e24a8a6681ef0f840c690fd0b2e40e202ac50b0ac2298ca2c8f9b0ff647b48258a9b0f5a2a4200ad305002a148400b839d070e0e9c395839100aa03dc08f817d28021a842698303205e3f0c0f7854502c609fe04a84f30c0607242384163934e058c503411f956626345588a1f14de0a7415d8167107620fc3d4877f023e2974350887c823f2ac419583ad27660a9c162827f037614c429940f7802a01541ce8391260a14842588387074e1cac07b811f0582024c350830303de0cd610a8065039a0bfc0eb89a101d60cfc41e863b10b10bfe2c98b05081e2b2a160c065039a17240eb85670c621efc4cd411f971a01942b381cd023e07c637a81d7133e19f44cd411f83ae164a02ac017260a1484549915726ce06440ca89f700aa02040b6811f22ce134c34e842900b103de1ce8391260a00542908387074e1cac07b84310aca07c40f680930d420bfc18182a703de49940f2816509be137428b9105130220ec103942683db10c42b2836f0dea07b450c89791426124428b919e83db15940f641f18e562e3409cc5650b921bd409c8517077a408c0314139930219f44c240f7802e0e741c89305002a14841d38a9322ae4d9c0c8819513ee01540408c8502da202408f855f2732459c256825b09a64d543f4401583fe005c1ce8387260a0e9c3958391002a15ec07b81390582038c14e83350a2207c42e586f5039227d426089f0866b34143d041f1853a07fc2888583033e172c37a82bb10720d1c20e81c902c70de40669117097d038e395801701e6038c396894300ca07c40b142c1802e0e741d381ef08ae106c18182b3069e0d4405d86e10d8a01b47984163a4ca058c1da41f1812614942c681e5a4ca05940b1c4e50dea14040e886b905d6058a0b2ca7513261d44197833c827303dc00b9305002a15ec1d3839d072207fc1c3872b0a524f8485a894122ae40940c892c513ee0f240b28503190a047c09c81db03ca07c46138b75186223e45f341f18b020e1c37a82bb107a203c0f88b1d158e17a4150863b0cc507c60cf81f085771bd403141f181260e1c41c883f068e1dfc20e81bb117a0334139846f03f6402c7e741e5985230cc4ff8b7707660a8475f41db951628dc53788f9152904e602d81ff01e6038c4a1850b076a04e487d87fd0f8e05fc51d8a8f153226d20bfc1ff21f61fe4810927d072904e623d8c1d07c249fc83340f7802e4c1400a857b074e0e741c883870e5607c409c828d02fe076c15d80f70581076e022894303da019209cc39103ca1cac0ed8139008a08c2146c525010617e4129828d1c2e4d22118c72b0e1608c419a832f14a907c600b839d0a52455c9b38191032a27dc0b6811f2732096c1aa83530d8a419a00ac017073a0e441c39305074e1cac062801503e20fdc20d835f03cb07943d0435f889a0d7c2884379936e07a41bc45118f1a269c57f847188e22b1a1afc29d039226dc1bc84ed06be281a276c017018a049c24f85cb03d212fe06b89f8889b07fc2b5801701e6038c93286c703a20e560ff856b0f1a1bd41ca441b83de4bfc22b43f783e2005400b80c5073a0e441c39305074e1cac079852927c225048ab90250322434c4fb816500b60e84066811d07c2419c8058b7904b617ec139854706c60a9c17786ed0bc20fdc3d0840d01c6067c6138c37188e2f9c1e9848313b5103651d8ab703d229ca1fbc1ff0ad60fdc3c686f5072a2bfc1ffc1e9158d0fde0ff83f707fe067c0dd877b0f021f1c420840d0dea451c392863f17c110366148c390a1a4de21ffca9f15161eac51b43f783fe15ac07183b507d6231c53543eb8dea1ae4830883b107e1ea43bf83150376081c29d922514650ed65488a3d05424e6a1d0c0c508de419c805825b267107c600a839d07220e1c98283a70e5601540f8817f83fe1e843c6856b0dea05fc1cac0450707284c33e8a1683e34c1402a839d07220e9c39581e503fe15ac0f882c180f22974559853314dd07c60ff856b008a07b60e8897f132614cc4c041e580ca0aea0edd265008a0ffa0bfc079143d04e614e807983da009202ac017018a0e74294915726ce06440ca939902da096c1aa835320ce1b1422683e0802b005c062839d072207fc1c39305074e1cac292807926160f04251875700de02041f081272016033402a801516f2411415981390c6a0bfc0b2867b0dc220641d8817f03b61e843c6856b0dea1c9441c8f9b20d2238425f417f8ef205fc7cd90691562228c50241db837614f40cf829d0b9241a43f0872482ff15ac3bc87811f36210483484bf09ba14448828a06802b189c04980f10c8e0054212817f0c4240e40e3854309ea3f2c41641c7a072))) (q (q (ReplayFast.packedGroup 6 0x214200cc3bb0946180200ac0550126014c00a8017073a0e9c982839100c6006403b81ef00ae14840a7809480af48240ad88b30ede12dc02c401980ae006400b839d072201540298387260a0e9c395827f13b2269c5028a0706f226dc35c914702d6033431d8207054220ec41e87a9101e0c5433282a708f6034c642812880af005c1d3806300320e741c880550126014c00a93050e560114290814f0d4201940f7805680cb011425880930669018e00c8017073a0e4402a809300a6005498283a70e560314031806500ee07bc139834d05fa1b8c37086a11e62093c9de815b212e12dc636406584fe27644d38a0706f226dc06684ec80c7005c0628019073a0e4402a8053070e4c1402286a11b764c0400b875700ca159c0e681f105fd00661ce839100aa014c1c39305074e018c00c80790539006600b83a700c600641ce839100aa024c0298015260a01dc0f7815b0a4202563508057a5060d3497d8273277a02ec36f8057284a269203cc72b0862159404980e324ca14840b281e509ba145c8828987107a07f442c40638032005c1ce839100aa014c00a9305074e1cac03188810e8a01dc0ad86210c4e148435080b480c7005c0628019073a0e4402a809300a600541c39305074e1cac21880630a421a846dd93010aca49940b286c703a21312031c01702b601dc00b815b0186113200cc39d072201540298015070e4c141d38011096e04cc159814f00b20a7400c80e280b3024c0f792830dc61b848ed824e8033005c98283a700aa00540a7839d0722014c03282b30266069c25b801901260e1c395844d078206e43138fa904ba071a02ac053002a05742588237002e0e741c8805502b2030401e803104e64604095812104ba0d3465291cf093e2f8c9f584c9045e230c2bf405580a60e9c395805500b2119c03c809480b301541ce839100a60e9c39582c080ab005409b81a70032005c1ce839100a608dc0c3813b070e4c141d3872b00aa2acc4c68ab10e8a297453782bb02ce0cac41d87710f524ecc102862f03e601648888a8b0a36062c02d810704a63e9c7d486e10dbe19e48c34059956618ec50f864701e22a7c06b8e3280ab00540298237002e0e741c88187070e0e9c3958431046207b493280c502be04e2029d3050a52005c4fb8015073a0e1c1d3872b072201540aa814d02a603bc02c846300c61ef4029889b115a22d429988e280c7118c258852913ee03142ba83c30f5a03dc0be847b093e047406680d101e206648058425115213fc2ae86f30dfe19ec0318c27282230da031c5731c520aea02cc153029a055425c8017073a0e44982852913ee0e1c1d3872b02c6014c06883e108de128402c81cd00c623620b1c567018a1eb40be80cd00b2018c07b849f039a2ccc95d83ce81ef0f84095801b00fe096c1b840638dea07342b38063107e20048258ae715ee0da43df40598ace073406688a116462de424a904b00b22cd2077c01500aa054c0a68155002e0e741c893050a5227dc1c383a70e5603dc3d680ef15162acc558888107f605f415d8a37019a2de441e807f153e0ea43ec86b281ef055425c872b002e014c46788bb110e2304439853310e9014e0a9814d02aa006c966825b04e64e640f992fb0b463e3402940ef802a01540a9814d02aa005c1ce8391260a14a44fb8387074e1cac3d6817d019a03dc0b18a23110a29cc5478b790d7205ac2898aa307a603ba0b1c0170f5a0e741c385650dea0e0c2b280170f5a0e9c395816314ce1da493e4163819a005c3d680c5073a0e1c1d3872b228e05ac41e883f0fb220043bf81bb0a76058c03f812b08f6127c915878f150d058e4548805003503de0668887156e2a445bc85652096125455280598ff21f543594055802e0e741c893050a5227dc1c383a70e560154022805927c22504483821301ee058c5f38b750c7620bc10382a11d8a18cc0ef923682c7005c98283a70a5227dc1ce839100aa011402c93e1120e03dc4a081ff002a04ec1c3872b057620e47cd81df0af6058c4f982bb107e1dfc41c86f50b0215b4257819f0f9a10740fd80cd03562f7c2608bdc83f711bc00d92cd201611aa0efc83f0efe20f43ec80f70f5a05f406681ab15fe22d45ee8b79100e2f820d5c3ff02ff067c9b7417d818a0e8409040f7842623945bb89ff259a133a02cc055008a07fc00b839d07224c142948015070e0e9c395846300b2077c3d08be70c322dd43cd941280b3118c2c08025095e0ee415d86f503562bb45d38839107e0d1c0b5877f083a06ec06680d7177a445c5dc850d0982457c5dd83d10f2d015600b839d07224c1429489f7074e1cac02a93e11282241c10980591566287c440863b14de28dc00d92cd2016081c0f482a104b6033406b8ec5024e02ac2328a9e80b34c142948017073a0154483894127c207fc1c889f7002a0e1c1d3872b0ac2142c02c80f7110a29cc20692cd0c761ae40669141235903de00b83a70e564c1400a852913ee0e7402a93e11282241c0ff856100b20e441c380f70af6058c0bf847b183a0f843074163812641b434384f901a219dc966900b04e607ec7e740f7802e0e9c3959305002a14a44fb839d00aa4f844a0890703fe158402c8391070e03143d6839502fe11ec08f83e1167205ac00d900b019a036c12d85fb07d6151c9894059910e006c966900b04b6) (ReplayFast.packedGroup 6 0x5e542838f1429002e3d9800f13961cf44ab8df1001e1c0400b8045141e01dc005807924cd002e022800f0016498203cccb700f101de6f88017008a003c18d40638dea1c8200bcdf100c6005c380800f0a4601dc65b92b720ea11dc4d78b4f0e8601e47aa81cd15ba0cdc5664077801e01dc18d40798aca28fc5278a53148a19fc9e34077801e01b60ec927a80cb3dd477282891df5005e6f88063002e073408d80170a421afc2b2800f159a2b8403283690ff21fec3fe90211bea1f1c31682850e1213742718ad50cf610b46dd86ed07622b4c2f0849507e9019600781d92096248c65b8ad280c7003c3034017801e283c00b8565001e294c93e81d3107e24244008cb72899005e0078a0f001e498200ac3690491004e1c982f8801f005414c8015019e2e6400a83810c96003c4d4800f00ee01e400a85770d4a18a4464814f00c60e0432586fb00ca005c1ce856f00260ad40f79283069a0d3c13986c501764b347c9806d041e0932009c0950a3a072400940958bc626da03cc065001e005410583810c96018c2b78079002a005c94b8077000e1c5c18440798026072407e40138d4e2b1a007c01500ee018c00b905306fa004c23b8079001e2f946228c250542081c2f4863b1e4e03b4761407980ee004c00a8381002e0e741c3905303fe0df4031918b012a01e2009c013002d02568bf883910763e6c3e38629012a2dac0f08b68812b0e9429c8bdd091e2f7a03cc01706fa01dc03188e517d2030c39c8b7680ef00540678b9900ee00541c0864b135201940318015070215e4325807700f22bb44d38339056101e60328063002a01dc1c0864b0af207dc03180150702192c03280170bbe462c0b5832d058e0724503864d074a20ec4db87ed0f52414418889f1059a4c2c10d4077802a005c1be806500c601e40ff807717862f946128c45028a20bc41c8f9b232618a4617407780ca01e40ff80150702192c0318077062501e600b801506fa01e494b407780ca07fc0318015002e0e041ce838706fa01dc8ab807f000e04ec2e681612302069c09b871904c618a4a0680cd012a2e9c5ef860517b90256143817f17722eec4d8877880ef11dc097921705ee0a84784406580ca0054031888100ee1d043608629122e0ab47c9839f03fe17b441085ef0baa076a03bc0630536018c00a8ab30702192c50f838d012a263455783330eda1ad418f8017074a193451b883b0fda1ea436c905100ed02560318aaf1102019400b837d1732030c23b8a6f19ea28da032c015019e005414c8b9900c6005452e8aaf00ca263419c8ab30d6a0e043258a1f002e29bc1c683fb0c9a28dc41d87ed0f524144858807784462a2c2f0945080cb018c00b837d14ba2abc54585190bca018c55986b5173229bc19683e90c99018e00a83810c96025402286c100ca26a45cc8095008a005431480630d8202d403b85150702192c03281cd03ae03ac22289a0816b1cac82d8bc8812b00541c0864b00ca025405a839f0e82042205ac0770e6e025400a83810c96019405a86c1021102d600a81ff0ac2019439680630702192c03b86d3012a02d450986b90c520e2c31d839b143102d60e893df131d02565cc801500ee0e0432580650c5202542b18ce9130d025639a85150d6a02545098979071618ec314873f2359025639a81d1071e18a405a4077802a0e0432585c900cb005400b92970e820df40328017002a4a5c3a0837d07020e741c3872b1732018c03b809514be2a3453890530a26125435c863b03fe15848d6409580ee005c00a92970e820df41c0839d070e018c06081ff0ac20252060d0530d120c0452c409580ee005c00a92970e820df41c0839d070e1cac5cc8063012a0304009c1ef00fe030c00991808187005c00a82b503de01fc12a824d0baa3e4a060c5150d6a11dc31d91ad023e125467a8a2e812b145435a8a590c7612548d64077802e005494b874106fa1cac0318a63156a2a44829849503fe43ec3fd87fd1f361f1c31481e11535018e00a92970e56018c02280150d8201dc04a85670072005c4d481d7039a2e6435a851510a6266c075832d107e0e9425d8801132a267c8f68f951341028e0d4825b0e31025603b80630072172203bc017002a4a5c3a0837d00c6019603c804480c7005414c8b9900c60054032898f03a21e0c5104065802a0e04325809500ee018c00a838101463404060833903a21eec0328a16818326044138985065a0192051c09500ee018c05185150d6a00541c08017073a4c2c1c380b503a20fcc50c40b58a2a1ad44c382eb03fa158c8d640a3812a01dc03192630a2a16240e887d6812b033c00a4093a3ba477c0bb832280ef00541c0864b00c61722032c4950339018e00b8015252e1cac3a0837d1732018c03280171732005494b874106fa0afc1c0915700fe001c03b86890a46053417889f71f62168480590cd01d2028c38c4077802e455c09d8b99000e01fc94b87410e560afc1c081ff0b9a058428585612302069c09b871904c604ac23d858b21f201da032c0171732005494b874106fa1cac31480791286019203cc7170d11019615f81ff0966019424a904b052a01de3fc869f14e1019653383a51519018e53a8ab5152246cc19684bb0ac618a454d401586e6005202cc57528310056325801480af378c0a693f280ab0a8443040538d1a)) (q (ReplayFast.packedGroup 6 0x14a40c884f10eea3e6c6fa877f027606d42668dc702fe02b4286867b019a2e4460686ec80af002c02380d101e22e8c3f58045004a004c56d83ab246200d40e489c70a52015c4fb807f01024f844d78fb717222e1c1e69043038617a440f85951e86384c62b82211da9015e0058047287e004e4089055002501160058811008a2dec427800b008a2dec06880f700162e840228b7b00ae2dfc02388110026415456d838d018615b407883b1075603445d181cb035e25140e2894113960aec41c883f1f361dfc266817f0a1a033406b8b9104862e5a009c00b008e20440098606808b002c5d180470fd60afc076400b81c603e40238811008a002c01c80eb159a2b3c077806c81f3011c40880d1008a00e407b40f1808e20445d180f1008a1fac07c80ed81da03444088741286503e60688047102203c402288a712ee2b6c30381cb27c214a44a289f71282006c07c837f16fd03e6023881101e201145d080d1114e072c4a281c513961bd44a080c3095e2e8c1c69061107e1dfc0bf80cd01ae2e5c1218b910a1a13048af8b9507a24d62078c0d1102248cc07880ed0292213c30340f181a2011c01c80f101ef052430340f1808e20440058039039a01b43038acd159e03be07789af0652011c40880d10a4227dc01c800b135e2b3c10990e281df011c01c881101a2181c036852113ee002c8ab941300fe054c2828203230103b64e580f1008d03a62f4875281a3011c5d180d101d203b407789ca81db03a40688b7b173a03b40238ba301ee2dfc14380c3039215dc4e3827d0a4603e4059918100fe50e207cc0e9173a2e8c5d080f716fe0e944d740f7808e2044074839105f103b607680e915b603a46f88b7e81db03b402380d101d2272c078cba301df0ee45bd40ed81d20344023881117462e745bd8adb050e030c3f5857720aa050a074c0d1008e20445d18039008a002c2b380e901d62b3c56686b7065a03b42bb8ae106ea03bc33d84bb15a6147c6dd8591205e46c446140ef865a1adc01c8567102201140eb899700da4f1c8c68ad3222a2b52076c0471022002c01c8acf065a1adc28a85671746272c1b4867f064103ae0e6804681d303a402340d1808e03445ce80e9807247da068c97701a2181a071c0470072181a068c057008e03445bf803928510346023881101a2272c82980451742038c4d78ba30749038e023881101a2272c829804517422044022905515b620d41c6816b033e204402288a70186143c2b686b71746193441c883b107e3e6c3f6877f039607d40dd8945019a035c8ab807f172e04ec56c8243099a2e541d98b9081a31c0422f881080af255c4084047808e283c8f38a530716015a023d27300ae204459b80470016293202bc811149a03a406880ed148a015c4e5825f0e82283c077926080af2044526800b1482294c35c805712fa145c0754057949a159407180c314a620440058a4101d203444388ba300ae2a4c5078533147d038e07480ed148a14944088a4d0016290452986b901a22e8c2b0850b01c6283c0e8897d010241b40c88503027603bc3a089cb20c2034c41c847b0f9503be40880e901a20204278819120da29340058ba32796196c5c289af1fa61912076c811149a002c5208a530d7203a45d18513092a034c4e586c10186158407240e9949a293c4088ba30016145452080ef141e05ac52980e9135e0cc42f390b3211e067440d853d090e124424a8777037629245238695148903a6527881100162904076897d0d6e14540688ba322ae01fc09d80e9139603c451f91970186148c2e1844a81e3034403f915714a621c45d1894100d2052c06185610c7646b423d848702522de452440e99022293c0778a0f14a6002c52085150e0204643a180e881df293c408800b14821adc28a80e281db20440058a410d6e1454075c1d1141e038e07180d11746294c069825e81d350dc51f40e381a2121c24884951492291c8248a4481a7159496f40d192120a444be8a4d03a650f450740cf830606f47d240c383fe2042060c747152e39fa05dd0b5125102d624f89288153193c7958f850cba3e02010c02102e6148c8298577096202a4636820d0baa00ac187837b135d02a6010817300ef1b0c1938341064900860b98523096201dc2e180a9016a46a401040b582e612c429180a9155a31944d78021049a173c2f8807f091212a46ce8d4d0502344a054c6c3041a11b44d74095812a03e40828e22812b38fc0888e0080ef003c29184b102e6414c2bb862900ee00ac90c820d01761a6438b80952352094c04dc07f0639025600787a31ab234ec13a8d1e80ef18a400786c300ee05cc291857709620254a0c80b522cd025604a86290d86168403b81730a4615dc25886990e2e1c54054809b268a141c85f83df029a4b347c440a984d2003c3d18d591a76495413d8dac812b18a403b857704e602ec38a809524aa15dc03b862904e602ec38a80950e2e1a640078523096205cc5568181097202a425384a50f4603cc04083e319fa32746ac8c77046a019c1db87591b321e1487985ad1b5102ee314800f0d8605cc291857709621344a0c8685016b4d142a6871f14b61d22054c0770aee1a6438b87150f460254053cd591b5a195c6d040958a4612c40b98aad01521b0c2d093450a0e157485f83df014e41da03cc039004901de2bb81732101) (q (ReplayFast.packedGroup 6 0x4c3b941578026055a0b0c01318b5057e00991ea8197004c065415b8026155a0acc0131511053e0098aaa8293004c2ee4143802626ca09ec013084504de00981c2825f004c81c412980262de208fc0132211046e00992908233004c983411180264b32084c0130e1d041e00992a681fb004c91640f98026402a076c01302f1038e00985f68193004c37c40c180261a3a05dc01320f902d60098fa68137004c7c94093802616a200dc0130035024612d800a80cb0f8c2ff4051802613fc27c805120163ebc00d405980ca0164290809280b3024402c800f06ee09b400f81890e361a4a049c059001e0ddc136809306822a5c3a381e2812701942588059001e0ddc1368a970e8e078c1a4834b0126220c3cf8d8119fa0b6c66c4093801e1d1c54b80910b7a01641bb826d25f6024c04d80b5017609b40f1834921d502d6255813d1cd5026e0f1801f0135024e54b874703c6007c049809b88ba038c6f8923a8127078c00f93d10f16065c0b681732475024602c800f06ee09b454b874705bd01de13c88b080cb0164007837704da007c54b874705be078c2de93a280b3003c1bb826d003e024402c815d00ca210c294818f03121ab412a823905a20d046e1925880cb0164048800f06ee09b4133801f00ee2a5c3a38065188605d2032c01f0d5a0b441a086751f1a0c645da806480ef003c1bb826d01220164049801f02ba2a5c3a386ef0d5a0b441a4834b0136167c7c6817300ee17646368f570a861544084409b801e2a5c1bb826d0e8e016400f80910dde1ab4168813702c200c412a834101fa024c133809b096a214410c8702813709b400f86ef0d5a0b4409b8161006209540ae85cd1f1a05cc10b83268127007c27e8a970e8e1bbc356809280b3003c3a3801300b21484048800f06ee09b4133801f0dd20ebc62186ef09fa1afc81c8f8d0c1a046c54b80c880b30244007837704da099c00f81890e36016497d85a325ee0b447c6809b0b2e48da04dc18905a20adc1a080b51eae062404982d1056e03f4258801f01da05cc060809b04a903061a080c105ba136403240ed82b20a7c018825501d745445b140b5803e3eec291823702b200c412a82168127041c6c040598026003c38d818901220ddc136801f0aea02d44d991e105a20d041a4834b1f1a0adc36180eb041a08442ec809300b218440848f56812736ec2ba81590126483401f81eb087e3d5c32791511bf62fca075c01f00ee3eec0b991de816b003c1bb827104da062438d86210dfa02d42cf85750122190407580f90ce6132c08884590ab23d5c32780ed05863cf207cc59f001e0ddc310827104da062438d86270dfa02d432085750122007c42882d1069203e4308811f1ead03e600986fd0b3e20b40848d8081d7167c00783770c4209c413681890e361bf405a86410aea099c00f843f089203ac42882d100b204dc0d6845c81d71bf4258867302221574064c12f068a046205ac575003e10841548349034e06940949001016a1162048c0130122173c30685b50525025e99693af12b1024607c80eb0ce6003c2cf85b506ee09b4133801f06ce2a5c3a3812f0292025c1cb8079115e024442a86e502ba05bc90a40918d5612d42cf83e71f2e1ab4041851f0122460204bc01f001e0ddc138826d01f2168c07586ab152e1d1c04b867b0856167c09d814301923e5c98589288193007c1b388550bf2053c0128ab115662a9c545850d0191053e0a7854b0b4e2a140648a82829f04c40e685a716261f9c58a4143801e2a5c1b38142812f167c2da821d047217fc04b8cbb080221540c6815c82932a5c3a38119025f3a2c78682c31e0504663a38a9702323d3413b8eec82331d1c54b80c105863cf413d8eea81d703e42d1859f001e0ddc136801f10a204643a381290cea03ac99b8dbb0b9a0574042918081831d1c54b80c104f63aca08cc59f0b6a003c2ff80970a4a1aec3a386ea81f3003c1bb826d003e03e47c681190252004c0078377003e26cc1368267070a1e4454b8233025e1c120a1ca2d18f22242097c01f06ce0e6403c8a2c8233004c00f80f91f1a16d4007837704da099c97d8fa702320d942a781a5025247849c886dd0dca04e40a9812f20160f642ff4139801e1172097c0130a9e15540a9900b02e24f545054129952e1d1c168411fa83240ac29081128233007c07c8f8d001e0ddc13683450231046e00f81e70b8a4e4208cc00f003e2a5c3a382d123c24e4437284c9146a04466c08cfd058635aa084c1070aba36bc16e8cfa820f33f416e8db081fb3a2c78682dd1e5903e6007874706ee37c407c80fd08ba4bec2a081730dae4f9c99b40fda5f6003c6f885b5003e4bdc372892908ba1e2c5be40f9802637c44d985d500ee05cc22e40f78a521bb2078cd491066330a077cee91dee195c77c40ed99f63a2c758855d0cba10fc75640eb9b824edc0ae40e383820d0487b40d193a609ac4bf40c3a582030c243848b12cd030e9608965093630aa056ceab0e2e3ab2036c6290015015e5d880392761011e1538718808b2b243af4013801e22fc43b803919c5003e007800b9746011c068800b008a009400980f70016011c068801315b6015c0368b7f0392439c4e3406d80ae030c023800b102203440788ba30fd601149eb89cb00262b6c0cf8ba10dea15cc1d8943f071a40143038839107e) (ReplayFast.packedGroup 6 0x136c8cc403b836e05fc49480cd0075022620f863908fe200c84a403b8102128434384690076048a026c1cd0392279c3d18a970e56032a01ec1b1001900de23c8bfa80670d0c39340298d6a158439a918e804f03fc5b0401f8a521afc0b99019055e085c1288245006601340a44005801e082a000c0290aaa154c01e8fd7003e009c5b68029007a3f5c00f8555004e154c1b184f7096200a401e800108163fac7eb800f000a1c0427582ef0dda0622000c03d0052009c00084b1228612d40a184491fae003c002870109ea13e427584190b6217542f6803701e23e843d282af013100f600780050e0200a425891430b8e12d42758449031e06d40a186b101c609645da8d551b4e19746cf400580b200a4258914300da00142588555274a0222002c4f509d6001401484b12286112420c800f033a03740c7803d010a058418540dd896200a48a1806d001e13ac0028feb09ee1bb406e8fd705da0622002c00501ba00a42589143096a0abc7eb81b501c5001606e938d05da0014258802909f248c47d08029096206fc8a1403d89ea13ac251932a800b13dc27586ed01ba4e3425880292286003c036818f182e00145ec833116c9001601480dd271a0bb469f84b1000a3fac6454029805206740004029807a00a4078c2ed0aa6155400f9082805300f401482ef003e03762aa80898aa606741b14029835600f406e84f509d6022420b812d01e2321c2d8921900523252078c197000a330c0d981fe811300f40f181ff01e202240028c9883ff12c42a541e3807a065c007801f0aaa154c258822f0112063c0ce8b5f06c60abc0f18c870366330a0f1c005191608fc1138c9318be31fa0cbc01f12e902260788005011104b601e8197011204b401e4197993204b600280f0811331ec25e8c90807b46740f1803309ea13ac98a84110112065c096803d258a01da096c5550aa212dc037811d0156006a03bc00f00ed022600781e3011208ac042808300ed02268ce803d001e078c01980dd09624bf4042808301122ecc0ff8a57175604b45b88c7a845f335464c81b31b21078e007805909d613d420b85bb096a12c4117803d233a4b2425881e303fe295c4e78baf028206c463d422f8e461abc2f6809a83ff07fc66a82d71af907fe16c82e51991078e2588bb311be07fa0b0c5550aa612d425b836106c60e5c15e40dd82c200f40b0800f09f213ac06e81930b36021497e416182c2067402c806d001e13e446a8189204a03720c4c1890e96355c0028c9a82c312dc0b08e11037f003c06ec5550aa6154427c854300ee11742518a27037e03740f141ff83fe279201ec03d25b1088636482211d6a1b3c75742218d9a1b2c758420b841624a20e0c59d0b2a0882076c1c102be03b2110c52102c9021e0258086843700e45d84057801e015c52b421988fa43720add193221e10da09ec80b10261f54400845b0a5a412a022c73d0089043697e818282031ccc1d2402d805a4d42051c86b014503ee0c3815a81eb13f409e409981320bcc08689e881730afc1dc4095812a386c71b80fb1e0d027604e8ff5017204046de409d81ea0272075c0eb0eb503fe01c8a2c817302e407f8ff4830b2a046088203030902e607f80b8842f0abc17d42138d7e03da108c32d041f2f5401c8a648417256401c890e81d70afc14f80ea8407304401c8a8083fb16e4120417d831a0d7208bc58702f9041678f83ed1e49018e5428a8314f229fc0318a7a8203041407d8db481eb040407a409d9c0a045c04e41fb801e24a20f5c48f17e104c60988c0880b307ac435805883f31244249895883bf00e40ef41f7801e07dc26b8bfa83ef12442438bf683eb2c3c2438b0a83e72bd450a8287162107c60a6801a83df020429484a1011d07ae00f81eb03db003c5d841eb801e007c0f681eb0072295a0f6c1b7003e4ec20f5c00f003e2b9207ac0ff1c0a03d470f40d39306295c1958a64817b034c0f5849f01c2108441b91d30a060f6c36a8643017a185446b81e283d7191c069c00f0346034c01c8c1503d601b454b87eb1ed6031430941eb8c6a18e44368c0081a7034c31a886d0f5d034e0078a8503da068c007806d152e29fc06981eb0c8e29ec24381ef1f02144c2518a7683d7127c07081eb20f107be2b286f5090e162c8b287f881a7140c0b7817b106e260c5328a7b0a2e0e2c35c848701a507b6007806d03cb079454141eb8c8e113c41b83db0285068e00781a283cf152c01c8c08834701b43a340bd817a068c99c41e58072304a0f1c587238a006c09b804108b10786584916d17f5077e0e68b0883b7304c01c836c82c71aec35e809a8017058c00540a38146002a003c0070015027e04f800a82af055c00541c78a92002a0b0c16100150026004800a8197032c00540238046002a0adc15b001507165a2800a83870d6400540b18162002a0a4c1490015050e0a1800a837b27bc00541b9920e002a08cc11900150446088800a836b188400541ad8c3e002a0d5c26f0015069e0fc800a818f031c005419d84ca002a0cbc261001502fe05f800a831f07bc005418b8c4e002a0c3c6250015060e139800a82c71bdc38a816282fb05ec9a2409b8136002a0bcc41d087105de59d8828818b03140054175801a3d220b1c62502c5059e9e7801a82cb04bc37640cf8baa14fa009c013019d027e009809e82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3c50a8b0f0ace004404681848123003c42d90fb0ffa1f1c28581ff0e1a2e0c09d915701c617a48a683f880b7003c50a8b0f12521174010800d0e5600dc06a81230122004457a81ff21ce2ae42f48513259e016c09d87fd17061f1c58683f9076248ca06ac00f142a008422e892901960032008c00f1252004422e40cb801e1d22046c00f08ba24a40408527043a2c3c3958b7d15ea1b6c09188e8807b003c0c28b0f08ba00840ff803d0e9a1ff43f688a515ea41d49d8867f269d00de00787468023003c01b8011142900de007808121ce1cac01b8bd5161e186c04881e50172072a01bc00f0102439c01c8af501221d1a003c00f0a524adc01080110156001c53f815d006e2992003c00f015601fc1ae816d0a5227dc95b80210e5600440e68bd5011a1ae40658c010386001c09440cb9cb603340e140ab801e49ba048c00f0022032c655802101560e2c04840ab801e0504248847f03de3002048c6b90042032c2b8821d060a1cac0088091083e18e439392230285024600780cb0022024458581cd1801024600786b90042032c2b8872b002202449d881ef03fe02ac587851301c902ae3958618812314a49f0869b01ce27dc094801b084e006c07c8111012202aa065c00f060a00440108a7f150a057401bc6b90ece003c248872b23de4b3c26d81ff14d207bc53d4011801e0084a2981a1041e038c30d81cb06520042013c00f150a00e460a4011801e0684a29816f0b0e14a408d81070fa640940088141004e3b2a010c00f03be2fea006c00f004200346f889fd1b8614dc60a8c01070e033401b945301c6009c06a4037801e14dc06689fd18021c440c2400d801e008401b8b0f019600340c2803b041100360078037001a008437d81b1035e065c604815b03fd032e0078b0f007608240c280cb0d1608c20a1c00f0c7a050a0cbc5770d320132010c00f00ae00340d881af006e15c401c81cd0df6065c040803b0922076c5868577211a013404f867b0d3200840c292a915e9076e00790fb04ba43e43fd83b1030a1f0c2348b0b083e10e20cbc03b001e07fc289842b259e2e0c3fe8b0d0fda061c432867b0d32095c0cb8184801b003c01b842b00ae00341178039039a2c5410b81ff03b6097c0c28261a4661a1481e425f801a4b3c3fe87ed0d6a218c071807f005d085e040802e83b7085c42d4189810207fa01bc05700f20da401b4079801e076a01bc00f007600dc0178079039a020458a8b1303fe144c0c4425d8a16442a12dc41503fd096604281fe84af003c0108749013d0956240918284a3003c01d864708c109362108249971207fa123c75501c5090e007820e8267003c1078333026507c600781f114f5079600781e48483003c099423f8b8218aa0bfc00f02fd07fe007823f03fe0b4a11fc00f17e1085e1f1842b07660f1c10b41ff801e07fa071c00f01c5013e007804e84733cec1658e6c846f003c53c803917f508d600792ca8467003c10442318cb6026a0efc1df14f105d60078a9680b301640ba400b80b2002a00fc059003d027e02c809e82af01640ab400980b20022117c0590af100be02c802e821b0164086422b80b2230a10dc0591d21085e02c8f5e84170164787420780b20d8a101c2030bca07fe5f8803914ed07c601c8c0083d710849c2418380b2060a0f1ca810676260a0e5c21b14ad072620592312436500423b41bf99da0daa0dbc3e30951003602c800c83673a141648f008077003c01d419b8f3e3f820cbd15515e906160078184831b047c8814189850a1f6c2d7417f854228b20b0cb1b012505765428a65071a28520a9c6910d46024a0a4c57509a9050e5ea8b0f13f6274406b83890efa05fa0a0c49103d504de09b81268267260c01c89e6804f009c4fd8039008d04b60a981f0822b003c3d140f181e23f5a00ec1150039048e5878491161104265408339130503fe540832d14c903c62fc8fc0819f091c06740e396c228b40138c788113003c3a54047840e299201ec4e116122c1c5868893161d00de01b8024807700ec39b80371509004600884b702664c9201dca7f006f022454b87a3007a1a6c5d88699181205142b686970d1600ec5878c150e56016403681ad013604bc0d2863b006e05bc0518c2d13a2011c1cb8857064d011e0518697025e1a6c5d88699181219ec5ea838b13f60ca402387df098e25ac2f684e6808f1e643d38297061a095c02340a38a52066a01bc089182a016401e8a9700762c3c3d1869b0c7606940368037001a06b45d8869918121a2c33d89e702ba21ec3ef87e50f4e40843e88df117aa1ae40b4832b26ea0e2c3948311185a06c44de82a70212196405191891c1900f654b87a30e56032c044803b161e2a5c3d1872b077e302407180590079002e005871e81c72a5c3d1872b01c614940d68187025e1baa071c08913ce0504480803702b62fc206ec0591279022601d80390dcd00ee0e6803b152e1e8c3958c090d3215dc37d804d90d61c7a01dca970f4612e40e48901006e07344f3804d0cf61a6c5d881450112300401d8bf112d6123c8c987e50fa221ac7bc800c807716145d8814507aa00ec0b986bf157243440c687c0807715b425c891517aa00ec0e5877904163e6c04084c7076211a2044c1cd152e1e8c026869b1762051433d8c15120200dc2b6841f08fe21ac00681b10112) (ReplayFast.packedGroup 6 0x640158035046a08dc0ff80270072013401981e7232623d42b440338d7200ec44b86a1035e0bf40b482a7062a081412785e10065013611b81ff007200ec0e5802506d201e409f82610a6900d611b81ff00723f0c01a9233031e079c09f81ca806b00ec03c80b9031e07b2015c00d001e009c35c838b007620bc41c883d101e006431d802b000a025c8d0402b83fe009c01c803b017a514c0d7806d00f21bd415c80c503e2060c0708421093e1b5200ccf9b0f86009c01c802b28a6020c0d78035046e0064251817703cd00d688881b1010617e401d857108fe29a420f83d111a60ec4219402b800a510c027401180da01e2006c00f001a046c008803b028220bc41f880103ae041c0ec80050ace412c0ff80810a4e10ac88a84a3026243ec04781f4801b039c01d800f033e05ac1c4800d015620bc41f877f0466073409c81fb0376061406680d7036210846e5849f23a611cc23a81ff03d64c9c2818597282617fc0f282170bd23b6a006c0ab007620bc31d883d0fb2203c0e681e1027207ec99881b1000f00ec11981850a5207bc0ff823500aa038c0dc80070019003e06a8243039a048a005cfc3001e002c61d85f122861a4404d400b801e002c0208fd722523f0c2e391430be2032c04f400ba28601042e3921125da003c7e182ed001601640b185ed01f5002e0058fc3001e171c06485ed0195002e0c791431f86147c071800f080601042e3921100160374067866100762e240fb8f251ea6089c770400f8056450c7e1851f0082171c908800f006a021c04f809d009a1534050818f030a038c08a85e71eaa048479440a1a2863f0c28f805b1fae094c0868c6c813b3f0c2e39143010e027c28f80350056003c61d86a504a608342ec8113022a3d5a043c7170e26021a04ac09d024a0012043d1430082171c9088fc30a3e016401ac69902c61bb2015c00f0322450c82980410b8e48440158fc30a3e02cc01a40598196013201ad143025a3f0c0078f9f09fe06ac37d810301420292007c035001e01642e391431f864844829808500550166007921b006a021c33d91010102021420280e30e2e00ec0ed80590159021e007921b035a061c38e94170a460204042840501c6030c0c2803b03b6032c11080599ea608ec7bf400f8e3a505c00781f307fa101490d8059023240340bd813880b3147c0c381ad018606147f38077010601bc07180990176179c96e81f71e9d003ea0b8035030e484438e81ad001e021c38b86f10d32054c01d80950226016204ac03b0a3e12c408b80b7010603ac02cc0591d3e397c1708056810f147c8ef822b045e03440eb81ec801f486c01a85c700b6450c7e192492422147c1fe81ad01b2021c04a800f0186044c08c900d02f602da061c69902c9025604a8585018635ca04ac51f012a403408687170076076c7a9410d862e4bb204ac1ad025e00140d58095022a076c7a78f531e0e1c4c38b865125da3d4409a92ac810f00140d581f3031e021c97a823f012903660ce81ab1f86450c01a85c724224924041806f1876043497680bb024e036409c4267808203e40cd42659efe0fc47bb423583fe08d424781de84c700ec119425f8156046a12ec0f303f5058629381fe812302446f740c1818204bc0b040ef81de3c9413d8f80848f093c123423d839a0042090c23d06b5040e0908103000908fe097823f023202620b3c16f2756059a118c1d5090e06820fcc3d503fd076e0fc81df0936076a0aec049006a055a03cc07902b9003e0078c2083c7003c0f14203801e080a0e5c00f0395011e00780468263003c0984109801e042207fc00f01fd078600781e0845f003c52b4063801e018a04cc00f01310846007821081d7003c07541e7801e079a0fcc00f03f107d600781f481a7003c0694097801e025a00bc00f002d044e00781128453003c114422d801e274210bc00f13f5083e007896a8413003c27041f3801e497a0f2c00f16c1077e0078bfa83b7003c4a941d5801e29ea0e1c00f161506c60078c00835f003c4f341a1801e29fa0cbc00f14c905b6007898282bb003c541415b801e2a120a1c00f142905060078b0e8247003c57a411b801e2c52088c00f15c9041e007899c81cf003c1cc40e5801e305206ac00f17a902467b683ef1ee102360d2813880d31494155405b896200047e0403d8eba4912008c00f004211744948b0f142a00449d8800d00b61cac01b80e3007a07fc0348b0d0a464adc57a85770a46003439581ff259e1ff4246808d03aa0612046d1570d0a48ca034c145170500f6007892908ba004402d80e300fe2854010800d006e1cac9d88527230a2bd4091806903e600f4586406980fe455c278822c807b003c3958a15161e159c0c28515065a1adc8f6918d0cde1fec33d85e10f86516c86f83b104322c2a008c00f007a01a4071801108ba149c494808126f6285401d802f024606bc0468b0d02aa4ac4088842e811b003c22e892901022c3c87d80d50ff606147cd835d26662e12034c00f007a24a4046845c807b003c587892908ba00840ff8091007a038c8ab80690276216c01d8b82812300ec007845d1526008458781ff091a0244494403d801e2854587845d030a039482980790e7600f2072c00f03fe0084587848d1252117401d809081ab003c040852716fa2bd428590bd21f5023629381b88023)) (q (ReplayFast.packedGroup 6 0x32c029844700fe01447cc4049806207cc02d8049088e10f4046855c809300ac05740358082016c223843d012e4284024402b806207cc020805b005615d48508035087a025c024c55d031a03e40358138806b010401a80f90092028201ac1f300b600c43cf402b806207cc02085c700b601fc01582668063012c018805d006a02f202ec6fb006200dc01d804b00a6171c05a818f0152175c05e802b043e00ec0718201030900c6224804b0df6063c2e3803b006e020402e80e300620182040c6fb006e1124025818f006a00ec0718061854a0182037c49b091606c2030c1ab01a20a2a02ec6fb006e00ec0c7805d01c6061415290ac80bb156c2a380f50ddd012e025818f0b8e010403f80b50df601742e8807d0d42017e01b8dc080bb063c37d817501c617a403780b5006e063c071842b057e37e479d805f00ba018404e8e2b00061d8c3b580e91cda3ce40aa8f55038203fa037c6fb0a8e0bbc17682af1d4e40c404c803700fa3d52025c18f0b8e010403f80e3016a1bec0f9805b02ea01bc0528081288e148c03e81850112012c17486c301bd01be22486fb031e02740f9806f01c617a40ba8037017212547bf410384c60362000c0010461040600081be81ff00040f140478002011a07dc001021103ce00080fe81d700040bf40638002018a069c00101a5005e000801681d300040a340e180020daa001c0010005037e000819681bb00042a540db800205b206cc0010285035e7178dfd02163e0a068ce210216377a05dc4850175033e000849b0341032e0b0852300fd00a600081a10a9600a40ad40258002075200fc01f004903263788190804b009400d40c5806603da061c17100d60d7203ad3e10036054403a81908143027405040bd80a602ba05dc497036102e600081a0816f027c87340b388aa060a037c1fd039100e60fc804d00dd005601c8014815b108405640b19e0e0b5410540af813a0012039c25906b9005600a8072815b07e4239408181e60202055c0f3036d029607985b2800b04ac00240a1824e0012029c0530009013602680048087010c002402b8056001204fc1890009027606280048137127c0024097823a0012047c0df0009022e070800480d701ac002407580ea0012043c0db000902160d9820a8107158c10c408187c6022a03fc3e3079901f61f1847680ef10640ff4073882207fa037c41303fd016624e81fe80ab0eec0ff4053894607fa026c4a103fd010e04181fe807317b40ff4035881607fa018c40903fd00ae03781fe804b01cc0ff401f80fa07fa00cc51f03fd00561eb81fe802314940ff400d84ca37da003c1870162095a000c0190272006400a80010386003400386bf0b0a007c0b9828f07ba14842588aad00a605040fd823d24420562003c0010032001c088801100f2007c0a0800d030a14540eb811b020e20c40fd8523256e038a00fc01100020064003811110b60504285803b00f21f9c08d401180da000400c823d0281001e00c813900020064003885b023600442778529030a00640008141002a070c01d81fb047a127c87e863500da01e437a938310f1004600680190002050400a81c303f608f45be8ddb13ee127c018814b025204da003d075001900060e680e5039a003401c8173003200440008007243a14d428681ff20da07ea003c001001a00e400886bf039a05cc01a8585007607b4012836900f202c429a850d03fe0f540be8ab88003003401c80110d7e07340b980350076006400f81ed004a0da403c80b10c7600043f2880f03f601b400381de800307b429a81450ada00ec012836900f2130c266804305c601b410790d10002339a00fc1cd00720044006921d0a6a15b40158079006e49f42a088390cf63e6c261813b003d00ae00c81fb0022003401c869b042617840de81cd243a14d4294803500da1a1c01581de808700ec0f682d9004900e600c8138806b00540e681b08057101c0ff4015802a00640fd4015802a00e411e80150072073424385670c7a00ec006813902e601b403c802b03fe48bc09e87fb00aa3e6c07192b722ae504c291813b0c2e08248d3402b82e60204293911521ce064c30b818502762e3a00ac02b030a0054006402b801a37c401540338bf207fa015c1410076003409c81730a524adc836822d01c603a40ff40199be2003200ac2631be20502009c02704bd00461318184801f01fc002400d801e00640c2800d0076009c417863b107a203c008801303fe08d49704013801a004411b85710076003c013882f107a203c41d87a90fda20e47cd87c30032061408080e3071618ec009816f0a4e021400a87d30fde4d0400281db03ce04ec15186670a1e44ec2664015846e15c401381850072161c01d81cb0422005483281a500f214d437d814f0c6e00140ed80af02f1004e0c286b7007200ec0d7813302d2088c29590b1062208142f0801303960b34012401380ee020c0e240118076003c0068027105e20ec3f68019030a0404071803900261f3c0d7852b0cf636ec0f387f10021004e01d800f001a009c417883b0fda00640c2810101c60e2c35b803903fe080c28c905108761b440998211000a19ec0b781ed017a010c0e780132205006600680390076003c013882f10761ea400c81e526ea07a47378240803300ec007800d004e20bc41d87a910723e6c1c5863b0d72) (ReplayFast.packedGroup 5 0xf2002c0c300e90006002809d00da05d400081a3001e16fc053800d002a02a4228844120f2007c87e80870272000c28184f507b6060c45e815d241e055c01f9018801f0014001802e800b01b40ba8001036a00140d1801b0c8e0b3c32181eb0056022c07580170272003c048401b834600140368175002a005c00d4005813a00140c1818b036a01b40ba800103460d3401780a9001a43f41ed920f0182015c005821a805f3f341678246802b068c0368175000200340459078801b08a40178f80800b02740c5806d02ea00040ce81a3001a0b3c002824b01d6019479585d321fa08a2006c003007600ac07580b9092a3bdc0068275048a3b82000c03b002a093411481a300023e0200ac015015a07e4045813902c2027c1678076802b00c400a804304b6000c64b80b2802b00c401d80eb01c600cc001806d0f9200540c28089215900ce04e803103063eac00082248063173c3e4402f890612540d8402b820a3ca200ac0110029007e1ee808f08e5006e7b98f1b0cae3dc200cc1d101b1002e31d80128007002c01b803b0032000c7eb80410b8e006c00f824b089200ac7a98f550cba3c32015c05701a603ec03490b8803f000c027801b013a1124002401b8006013c00580790082171c1d883cb003600ec05c80210922067491b80ee803700ec23d804d01b602e401080250a2e48a494980828007006c224801f003610ac00c80570b8e01040058fd7035606d4001807f005604bc02f402b807601e40c280890cfe3e0c24a80b8800700ec03c8181043a09640158185011219fc06b8dfd1c5e019c3b08002805704bc062401f8b8e0104065801900163f5c02d81ab003e1ab403f80f118824e7412c80770ce2025427d909d01fa066a00fc01b036a171c00c800b1fae007c3468093006e028a00fc4cb0036015401d801900ae002c0c28a7d22ba02245df85e5003e08e4017401b80323f5c2e3804107960964065913d00323f5c2e380410796006c011c259006613c406480f6801701b4005401f80323f5c007825d0b8e010400c8fd704b20f2c03f80710496003c065816f02ce0654265814d02be02ec0da84490452059412840198032008c00dc1030309006600f816f0036450c0aa85c700820f2c00c81948047006c8a18a93003f006c8a185c700820f2c00c805b031e038c09c80db03e6007c121832f008e08540758eba803f0e5c011401b805620d402d81f30062006c0d4879e8037171c02080cb003605c40cc801f20e601fa015c04f005600c40f980410b8e016c0508053088e10f401a807f0aba069407c81390082171c06581711f3100ae0158031009202bc41a85c70082))) (q (q (ReplayFast.packedGroup 4 0x3c7c06a80cd03d20772001c001019e00340078003007616d400e801b010900761518000800706ac001401b857e01b4006820b1e0e3c9416c8f230dc23f1a007c0030356000400782a3001a082c742801d1e39003e001805703e601b401d800d0002114c22185b901660a8c6a5820b1e0e009c792400380da003400085b50076003c02b81f30006060c00d82a31a96082c7838f25003e3c742288441004f0d5c45e8f0105fa217c78b83070dc21aa43358100803f0034105801d805a1e243db80e08007015c0068001033a000c0e381a7031e21bc10380e305ea0bb40a482a51cb23c7479184bd01b9003e0068001057e003c00d819d0006071c98a886f003a081a00dc00d00020a8c742400f801a000415180b0801b062c007800d01c60004027825d0156058412c913c801f003c00680e30002013c12e816f00da01e423d801b078a01ec9af835d00ae0614079867f0051006e036800104ba003c02c8079007611ec076838704ba02e4005802701be159428991ae801f00046f8825c801b01b401d821d001a01640758037001d003610e8001009e09740b7858700da00ec07585e9006e355c794807d0a52003200ac25d0001003e1148a50801b46a4032400180da01e4000803b0136014c3238229006e3cac01280b90aca004c12a86f50506) (ReplayFast.packedGroup 3 0x37a439280d901160052008c09f0021007e007863b054610d4022880b09ba40846874015871641ec06f40038006003c01d80b90922145c8f787f92042003605c87b900190046008804d002a00e200ec0b9030a124400588ab002500562df8611002a092200dc16f00e500060008022803300040314015800248da007c001004100366f880de8007006405c400180da00dc01d800d0002006c01d800f00060054715865d1c4100560878000801f003c05f80c7002a047c7c8400f80da00ec0068001006e003c037801b85463c92007c01500020a8c036803b001a000421580371e4a126424d80e5035611541cb80ad1d16)) (q (ReplayFast.packedGroup 2 0x5c00a80b90922158c005800301b600ec008800701ba142c87d91ad0ff61ad47cd81851572233405b40158172074c06c800d801e069405c84910ac6000c06d803b27ba00346f880cd107e090c40081e920961664071801b03090046005800f00f21bd401d800301b602e400c801d003e004496787f92042) (q (ReplayFast.packedGroup 1 0x5405c84910ac6002c00180db0076004437d800701be039c35c83a304c600248d68025030a0014284851300ae027c30c80390002038a003c00f001a) (ReplayFast.packedGroup 0 0x26003c006801701b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29154 : (runProg 6 (evenMask 217) (s29154,get4 s29154 0) p29154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h32 h56 h78 h81 h88 h92 h93 h112 h118 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u87 := (R u23 Z1148 23)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u81 81),(R Z5046 u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1873,(R (R Z5769 u32 32) u112 112),Z1873,Z1873⟩,⟨Z2678,(R Z6891 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z185,(R (R Z4172 u78 78) u112 112),Z185,Z185⟩,⟨(R u23 Z1155 23),(R (R Z5154 u32 32) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2054,Z6048,Z2054,Z2054⟩,⟨Z2962,(R (R Z7424 u88 88) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z360,Z4749,Z360,Z360⟩,⟨(R Z1357 u92 92),Z5255,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),Z6352,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3158,(R Z7637 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z565,(R Z4909 u78 78),Z565,Z565⟩,⟨Z1560,(R Z5451 u22 22),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6568 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3467,Z7841,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R Z5070 u78 78),Z991,Z991⟩,⟨(R u109 Z1918 109),(R Z5797 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 Z2770 118),(R Z6981 u88 88),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4252 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5175 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2082,Z6112,Z2082,Z2082⟩,⟨Z2988,Z7455,Z2988,Z2988⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4768,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1408 u92 92),Z5283,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6402 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3232,(R Z7673 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u109 Z657 109),Z4929,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (R Z5502 u22 22) u112 112) u127 127),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),Z6672,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R (R Z5090 u22 22) u78 78),Z1008,Z1008⟩,⟨(R u118 Z1975 118),(R Z5862 u127 127),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7134 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z285,(R Z4580 u32 32),Z285,Z285⟩,⟨Z1308,Z5199,Z1308,Z1308⟩,⟨Z2177,Z6182,Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z7506 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z472,(R Z4804 u22 22),Z472,Z472⟩,⟨(R u93 Z1493 93),(R Z5305 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R (R Z6456 u88 88) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3303,(R Z7733 u92 92),Z3303,Z3303⟩⟩,⟨⟨(R Z773 u80 80),(R Z4958 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1772,Z5640,Z1772,Z1772⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6742,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3637⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,⟨Z1126,(R Z5125 u78 78),Z1126,Z1126⟩,⟨Z2021,Z5986,Z2021,Z2021⟩,⟨(R u56 (R Z2861 u54 54) 56),Z7257,(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z335,(R Z4700 u112 112),Z335,Z335⟩,⟨Z1324,(R (R Z5221 u22 22) u127 127),Z1324,Z1324⟩,⟨(R u43 Z2216 43),Z6300,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3089,Z7556,Z3089,Z3089⟩⟩,⟨⟨(R Z510 u78 78),Z4868,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1516 93),(R (R Z5377 u32 32) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2330 45),Z6510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,Z7782,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5013 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5688 u112 112),Z1833,Z1833⟩,⟨Z2628,(R Z6839 u92 92),Z2628,Z2628⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R Z5055 u127 127),Z960,Z960⟩,⟨Z1878,(R (R Z5774 u32 32) u112 112),Z1878,Z1878⟩,⟨(R u49 Z2694 49),Z6903,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,Z4192,Z189,Z189⟩,⟨(R u23 Z1159 23),(R Z5159 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2058,(R Z6056 u88 88),Z2058,Z2058⟩,⟨Z2970,(R Z7431 u88 88),Z2970,Z2970⟩⟩,⟨⟨Z365,(R (R Z4753 u22 22) u78 78),Z365,Z365⟩,⟨Z1362,(R Z5269 u32 32),Z1362,Z1362⟩,⟨Z2242,(R Z6362 u92 92),Z2242,Z2242⟩,⟨(R Z3180 u54 54),(R (R Z7647 u88 88) u92 92),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4914 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u23 Z1589 23),(R (R (R Z5468 u22 22) u32 32) u112 112),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u16 Z2453 16),Z6582,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,(R Z5075 u78 78),Z995,Z995⟩,⟨Z1939,(R (R Z5810 u112 112) u127 127),Z1939,Z1939⟩,⟨(R u118 Z2780 118),Z7029,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4432 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u29 29),(R Z5180 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6120,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2993,Z7474,Z2993,Z2993⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4774 u32 32),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1415,Z5289,Z1415,Z1415⟩,⟨(R u107 Z2278 107),(R Z6412 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3237,(R Z7681 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4934,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5608 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6688,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z5095 u22 22) u78 78),Z1025,Z1025⟩,⟨(R u118 Z1981 118),(R Z5872 u127 127),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7193,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4596,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1312,Z5205,Z1312,Z1312⟩,⟨Z2200,(R Z6194 u92 92),Z2200,Z2200⟩,⟨Z3063,(R Z7522 u92 92),Z3063,Z3063⟩⟩,⟨⟨Z485,(R Z4833 u112 112),Z485,Z485⟩,⟨(R u93 Z1498 93),(R Z5312 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R Z6466 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),(R Z7740 u92 92),(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4963 u22 22),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1779,(R Z5651 u127 127),Z1779,Z1779⟩,⟨Z2575,Z6792,Z2575,Z2575⟩,Z3656⟩⟩,⟨⟨⟨Z167,(R Z4120 u127 127),Z167,Z167⟩,⟨(R u118 Z1131 118),(R Z5130 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R u56 (R Z2866 u54 54) 56),Z7269,(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨Z348,(R Z4732 u127 127),Z348,Z348⟩,⟨Z1338,Z5240,Z1338,Z1338⟩,⟨(R u43 Z2225 43),(R Z6312 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3100 u92 92),(R Z7577 u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4884 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1538,(R Z5385 u112 112),Z1538,Z1538⟩,⟨(R u45 Z2334 45),Z6530,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,Z7790,Z3413,Z3413⟩⟩,⟨⟨(R Z906 u22 22),(R Z5018 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1841,(R (R Z5701 u112 112) u127 127),Z1841,Z1841⟩,⟨(R u56 Z2647 56),Z6850,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z5060 u78 78),Z982,Z982⟩,⟨Z1884,(R (R Z5780 u32 32) u112 112),Z1884,Z1884⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6937,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z193,(R Z4216 u32 32),Z193,Z193⟩,⟨(R u23 Z1164 23),(R (R Z5164 u78 78) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u56 Z2063 56),Z6074,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2978,Z7441,Z2978,Z2978⟩⟩,⟨⟨Z369,(R Z4759 u78 78),Z369,Z369⟩,⟨Z1383,(R Z5274 u32 32),Z1383,Z1383⟩,⟨(R u43 Z2246 43),Z6374,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3185,(R Z7655 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4919 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1599 93),(R (R Z5476 u22 22) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2499 49),Z6594,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R Z5080 u78 78),Z999,Z999⟩,⟨Z1961,(R Z5830 u112 112),Z1961,Z1961⟩,⟨(R (R u118 Z2784 118) u120 120),Z7086,(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4476 u32 32),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1284,(R (R Z5185 u78 78) u112 112),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6132 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2997,Z7482,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z423 1),Z4778,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1422,Z5295,Z1422,Z1422⟩,⟨(R u45 Z2301 45),Z6426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3267,(R Z7694 u92 92),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z685 16),Z4939,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1731,(R (R Z5612 u32 32) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z6712,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4052 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),(R (R Z5100 u22 22) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u118 Z1986 118),Z5962,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u56 Z2847 56),Z7218,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z309,Z4624,Z309,Z309⟩,⟨Z1316,(R (R Z5212 u22 22) u32 32),Z1316,Z1316⟩,⟨Z2204,Z6214,Z2204,Z2204⟩,⟨Z3073,Z7531,Z3073,Z3073⟩⟩,⟨⟨Z499,(R Z4859 u32 32),Z499,Z499⟩,⟨(R u93 Z1505 93),(R Z5342 u32 32),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2322 109),(R Z6482 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z7756 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z784 16),Z4982,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1784,(R Z5665 u32 32),Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩⟩,⟨⟨⟨Z175,(R (R Z4132 u22 22) u78 78),Z175,Z175⟩,⟨(R u118 Z1141 118),(R Z5135 u78 78),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2043,Z6012,Z2043,Z2043⟩,⟨(R u113 Z2924 113),Z7292,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4738,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,Z5245,Z1343,Z1343⟩,⟨(R u107 Z2229 107),Z6326,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3104 u92 92),Z7602,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4896 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1546 93),Z5405,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2338 45),(R Z6546 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,Z7807,Z3434,Z3434⟩⟩,⟨⟨Z921,(R Z5024 u112 112),Z921,Z921⟩,⟨Z1853,(R (R Z5756 u32 32) u112 112),Z1853,Z1853⟩,⟨Z2664,Z6863,Z2664,Z2664⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z986 u81 81),(R Z5065 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1888,(R (R Z5787 u32 32) u127 127),Z1888,Z1888⟩,⟨(R u113 Z2720 113),Z6950,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1172 23),(R Z5170 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u56 Z2068 56),Z6094,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2984,(R Z7448 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z380,(R (R Z4763 u78 78) u112 112),Z380,Z380⟩,⟨Z1401,Z5278,Z1401,Z1401⟩,⟨(R u43 Z2250 43),Z6392,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3197,(R Z7664 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4924,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5494 u22 22) u112 112),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2508 113),Z6652,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z5085 u78 78),Z1003,Z1003⟩,⟨(R Z1967 u54 54),(R (R Z5846 u112 112) u127 127),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2795 56),(R Z7109 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4560 u32 32),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u93 Z1293 93),(R Z5193 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,Z6158,Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z7500,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z455,(R Z4783 u127 127),Z455,Z455⟩,⟨Z1429,Z5300,Z1429,Z1429⟩,⟨(R u45 Z2309 45),Z6442,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u56 Z3275 56),Z7703,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4949,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1756,(R Z5620 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6722,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5118 u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1991,Z5978,Z1991,Z1991⟩,⟨(R u56 Z2857 56),(R Z7232 u88 88),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z328,(R Z4656 u112 112),Z328,Z328⟩,⟨Z1320,(R Z5216 u22 22),Z1320,Z1320⟩,⟨(R u43 Z2211 43),Z6232,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3077,Z7538,Z3077,Z3077⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4863 u32 32) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1510 93),(R Z5362 u127 127),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2326 109),(R Z6492 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R Z7768 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z792 16),(R Z4997 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u107 Z1819 107),(R Z5670 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6820 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩,⟨⟨⟨Z180,(R Z4156 u78 78),Z180,Z180⟩,⟨(R u23 Z1151 23),(R (R Z5149 u32 32) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2048,Z6032,Z2048,Z2048⟩,⟨Z2942,Z7405,Z2942,Z2942⟩⟩,⟨⟨Z356,Z4744,Z356,Z356⟩,⟨Z1353,Z5250,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6340,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3139 109),Z7631,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4904 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1552 93),(R (R Z5433 u22 22) u32 32),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2363 109),(R Z6558 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3462,Z7826,Z3462,Z3462⟩⟩,⟨⟨Z926,(R Z5037 u112 112),Z926,Z926⟩,⟨Z1863,(R Z5762 u32 32),Z1863,Z1863⟩,⟨Z2674,Z6877,Z2674,Z2674⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z934 u81 81),(R Z5048 u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1875,(R Z5771 u32 32),Z1875,Z1875⟩,⟨(R Z2679 u120 120),Z6892,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z186,(R Z4180 u78 78),Z186,Z186⟩,⟨(R u23 Z1156 23),(R (R Z5155 u32 32) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u56 Z2055 56),Z6050,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2963,(R Z7425 u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z361 16),(R Z4750 u127 127),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1359 u92 92),Z5256,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6354 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3165,(R Z7642 u88 88),Z3165,Z3165⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4911 u32 32) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1563,(R (R Z5464 u22 22) u32 32),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6570,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3488,Z7842,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R Z5071 u78 78),Z992,Z992⟩,⟨(R u109 Z1924 109),(R Z5802 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 Z2777 118),(R Z6995 u92 92),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4296 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5176 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2088,Z6114,Z2088,Z2088⟩,⟨Z2989,Z7456,Z2989,Z2989⟩⟩,⟨⟨(R Z401 u80 80),(R Z4769 u22 22),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1409 u92 92),(R Z5284 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6404 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3234,(R Z7676 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u109 Z659 109),Z4930,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5508 u22 22) u127 127),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6678,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,⟨Z1009,(R (R (R Z5092 u22 22) u32 32) u78 78),Z1009,Z1009⟩,⟨Z1976,(R Z5866 u112 112),Z1976,Z1976⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7139,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z286,(R Z4584 u32 32),Z286,Z286⟩,⟨Z1309,Z5200,Z1309,Z1309⟩,⟨Z2178,(R Z6186 u88 88),Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R Z7507 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z475,(R Z4806 u22 22),Z475,Z475⟩,⟨(R u93 Z1494 93),(R (R Z5306 u112 112) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u127 127),(R Z7736 u92 92),(R (R (R Z3311 u112 112) u120 120) u127 127),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4959 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1774,(R Z5644 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6758,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨Z162,(R Z4104 u112 112),Z162,Z162⟩,⟨Z1127,(R (R Z5126 u78 78) u127 127),Z1127,Z1127⟩,⟨Z2022,(R Z5990 u92 92),Z2022,Z2022⟩,⟨(R u56 (R Z2862 u54 54) 56),Z7262,(R u56 (R Z2862 u54 54) 56),(R u56 (R Z2862 u54 54) 56)⟩⟩,⟨⟨Z341,(R Z4704 u112 112),Z341,Z341⟩,⟨Z1325,Z5235,Z1325,Z1325⟩,⟨(R u43 Z2222 43),(R Z6304 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3090,Z7565,Z3090,Z3090⟩⟩,⟨⟨(R Z511 u78 78),(R Z4871 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1517 93),(R Z5379 u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2331 45),Z6514,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,Z7784,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5014 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5693 u112 112),Z1837,Z1837⟩,⟨(R u56 Z2635 56),(R Z6842 u92 92),(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5056 u127 127),Z970,Z970⟩,⟨Z1879,(R Z5776 u32 32),Z1879,Z1879⟩,⟨(R u49 Z2700 49),(R Z6905 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z190,(R Z4196 u22 22),Z190,Z190⟩,⟨(R u23 Z1160 23),(R (R Z5160 u78 78) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2059 56),(R Z6062 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2973,(R Z7433 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z366,(R Z4755 u78 78),Z366,Z366⟩,⟨Z1365,(R Z5270 u32 32),Z1365,Z1365⟩,⟨(R u43 Z2243 43),(R Z6364 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3181,(R (R Z7649 u88 88) u92 92),Z3181,Z3181⟩⟩,⟨⟨Z589,(R Z4915 u78 78),Z589,Z589⟩,⟨(R u23 Z1590 23),(R (R Z5470 u22 22) u32 32),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2456,Z6584,Z2456,Z2456⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z996,(R Z5076 u78 78),Z996,Z996⟩,⟨Z1943,(R Z5818 u112 112),Z1943,Z1943⟩,⟨(R (R u118 Z2781 118) u120 120),Z7030,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨Z244,Z4448,Z244,Z244⟩,⟨Z1278,(R Z5181 u78 78),Z1278,Z1278⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6124 u88 88),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2994,Z7477,Z2994,Z2994⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4775,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1416,(R Z5291 u127 127),Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z6414,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,(R Z7686 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z674 16),Z4935,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5609 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z6702,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4029 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z5096 u22 22) u78 78),Z1031,Z1031⟩,⟨Z1982,(R Z5907 u88 88),Z1982,Z1982⟩,⟨(R (R Z2839 u87 87) u127 127),Z7201,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),Z4600,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1313,(R Z5207 u127 127),Z1313,Z1313⟩,⟨Z2201,Z6198,Z2201,Z2201⟩,⟨Z3065,(R Z7525 u92 92),Z3065,Z3065⟩⟩,⟨⟨Z488,(R Z4839 u32 32),Z488,Z488⟩,⟨(R u93 Z1499 93),(R (R Z5317 u22 22) u32 32),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z6470 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7745 u92 92),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4964 u22 22),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1780,(R Z5652 u127 127),Z1780,Z1780⟩,⟨(R u49 Z2586 49),(R Z6794 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3671⟩⟩,⟨⟨⟨Z172,(R Z4124 u78 78),Z172,Z172⟩,⟨Z1138,(R Z5131 u78 78),Z1138,Z1138⟩,⟨Z2034,Z6006,Z2034,Z2034⟩,⟨Z2893,Z7282,Z2893,Z2893⟩⟩,⟨⟨(R Z349 u87 87),(R Z4733 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1340,Z5241,Z1340,Z1340⟩,⟨(R u107 Z2226 107),Z6314,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3101 u92 92),Z7587,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4888 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R Z5392 u112 112),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2335 45),Z6532,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3415,Z7795,Z3415,Z3415⟩⟩,⟨⟨Z907,(R Z5019 u32 32),Z907,Z907⟩,⟨Z1847,(R Z5753 u32 32),Z1847,Z1847⟩,⟨Z2648,Z6851,Z2648,Z2648⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R Z5061 u78 78),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1885,(R (R Z5781 u32 32) u112 112),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6941,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u1 Z195 1),Z4220,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1166 23),(R Z5166 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2065 56),Z6082,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2979,Z7442,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z370 16),(R Z4760 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1385,(R Z5275 u32 32),Z1385,Z1385⟩,⟨(R u43 Z2247 43),Z6380,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u118 Z3186 118),(R Z7657 u88 88),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4920 u78 78) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1601 93),(R Z5478 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),Z6598,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R Z5081 u78 78),Z1000,Z1000⟩,⟨(R Z1964 u54 54),(R (R Z5831 u112 112) u127 127),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R (R u118 Z2786 118) u120 120),Z7092,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z4484,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1286 93),(R (R (R Z5186 u78 78) u112 112) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6134,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2998,Z7487,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z434 65),(R Z4779 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z5296,Z1423,Z1423⟩,⟨(R u45 Z2306 45),Z6430,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u56 Z3269 56),(R Z7695 u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z688,(R Z4942 u32 32),Z688,Z688⟩,⟨Z1742,(R Z5614 u32 32),Z1742,Z1742⟩,⟨(R u49 Z2532 49),Z6713,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5101 u22 22) u78 78) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1987,Z5972,Z1987,Z1987⟩,⟨(R u56 Z2848 56),(R Z7227 u88 88),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4632 u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1317,(R Z5213 u22 22),Z1317,Z1317⟩,⟨Z2205,Z6222,Z2205,Z2205⟩,⟨Z3074,Z7533,Z3074,Z3074⟩⟩,⟨⟨Z500,(R Z4860 u32 32),Z500,Z500⟩,⟨(R u93 Z1506 93),(R Z5347 u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R Z7758 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z786 16),(R Z4986 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u43 Z1789 43),(R Z5666 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3677⟩⟩,⟨⟨⟨Z176,(R Z4140 u78 78),Z176,Z176⟩,⟨(R Z1142 u88 88),(R Z5136 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R Z7399 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨Z1350,(R Z5246 u127 127),Z1350,Z1350⟩,⟨(R u107 Z2230 107),Z6330,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,Z7604,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4897 u112 112) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1547 93),(R Z5409 u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2339 45),(R Z6548 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3439,Z7816,Z3439,Z3439⟩⟩,⟨⟨Z922,Z5030,Z922,Z922⟩,⟨Z1856,(R Z5758 u32 32),Z1856,Z1856⟩,⟨Z2668,Z6871,Z2668,Z2668⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3858,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z5066 u78 78),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1889,(R (R Z5788 u32 32) u127 127),Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4236 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1173 23),(R (R Z5171 u78 78) u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2069 56),Z6098,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2985,(R Z7450 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z383,(R Z4765 u78 78),Z383,Z383⟩,⟨Z1403,Z5279,Z1403,Z1403⟩,⟨(R u43 Z2251 43),Z6394,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u118 Z3199 118),(R Z7666 u88 88),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4925,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1655,(R Z5496 u22 22),Z1655,Z1655⟩,⟨(R u113 Z2509 113),Z6654,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R Z5086 u78 78),Z1004,Z1004⟩,⟨(R Z1969 u54 54),(R Z5854 u112 112),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z7112 u88 88),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z276,(R Z4564 u32 32),Z276,Z276⟩,⟨(R u93 Z1299 93),Z5195,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2169,Z6160,Z2169,Z2169⟩,⟨(R u107 Z3028 107),(R (R Z7502 u88 88) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z459,(R Z4789 u32 32),Z459,Z459⟩,⟨Z1433,Z5301,Z1433,Z1433⟩,⟨(R u45 Z2310 45),Z6448,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3276,Z7726,Z3276,Z3276⟩⟩,⟨⟨Z750,(R Z4954 u22 22),Z750,Z750⟩,⟨Z1768,(R Z5627 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6725,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,⟨(R u93 Z1076 93),(R Z5121 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2017,Z5980,Z2017,Z2017⟩,⟨(R u56 Z2858 56),Z7247,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z330,(R Z4676 u112 112),Z330,Z330⟩,⟨Z1321,(R (R Z5217 u22 22) u112 112),Z1321,Z1321⟩,⟨(R u43 Z2212 43),Z6294,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3078,Z7541,Z3078,Z3078⟩⟩,⟨⟨(R Z507 u78 78),(R Z4865 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1513 93),(R Z5373 u32 32),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2327 109),(R Z6494 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3353,Z7773,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z795 16),Z4999,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u107 Z1827 107),(R (R Z5671 u32 32) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6823 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3686⟩⟩,⟨⟨⟨Z181,(R Z4160 u78 78),Z181,Z181⟩,⟨(R u23 Z1152 23),(R (R Z5150 u32 32) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,Z6034,Z2049,Z2049⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨Z357,Z4745,Z357,Z357⟩,⟨(R Z1354 u92 92),Z5251,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2235 107),Z6346,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7632,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4905 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1554 93),(R (R Z5438 u22 22) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6560 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3463,Z7831,Z3463,Z3463⟩⟩,⟨⟨Z927,(R Z5042 u112 112),Z927,Z927⟩,⟨Z1866,(R (R Z5763 u32 32) u112 112),Z1866,Z1866⟩,⟨(R Z2675 u120 120),Z6882,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z5049 u112 112),Z936,Z936⟩,⟨Z1876,(R Z5772 u32 32),Z1876,Z1876⟩,⟨(R Z2680 u120 120),Z6895,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z187,(R Z4184 u78 78),Z187,Z187⟩,⟨(R u23 Z1157 23),(R (R (R Z5156 u32 32) u78 78) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2056,Z6052,Z2056,Z2056⟩,⟨Z2965,(R Z7428 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z363,(R Z4751 u78 78),Z363,Z363⟩,⟨Z1360,(R Z5257 u127 127),Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R Z6356 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3177,(R (R Z7643 u88 88) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u16 Z577 16),(R Z4912 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1571 u78 78),(R (R Z5466 u22 22) u32 32),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6574,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3489,Z7847,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,(R (R Z5072 u78 78) u127 127),Z993,Z993⟩,⟨(R u109 Z1925 109),(R Z5808 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 Z2778 118),Z7003,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4332 u22 22) u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1220 56),(R (R Z5177 u78 78) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6116,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2991,Z7458,Z2991,Z2991⟩⟩,⟨⟨(R Z402 u88 88),Z4771,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),Z5286,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2276 107),Z6406,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3235,(R Z7677 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4931,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5588 u32 32),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2516 113),Z6680,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3560⟩⟩,⟨⟨⟨Z88,(R Z3980 u78 78),Z88,Z88⟩,⟨Z1018,(R (R Z5093 u22 22) u78 78),Z1018,Z1018⟩,⟨(R u118 Z1979 118),(R (R Z5867 u112 112) u127 127),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7142,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4588 u32 32) u127 127),Z289,Z289⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨Z2179,(R Z6188 u88 88),Z2179,Z2179⟩,⟨(R Z3047 u127 127),(R Z7509 u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z478,(R (R Z4808 u22 22) u112 112),Z478,Z478⟩,⟨(R u93 Z1495 93),Z5310,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z6460 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3313 u112 112) u127 127),(R Z7738 u92 92),(R (R Z3313 u112 112) u127 127),(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4960 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1775,(R Z5645 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6784,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,⟨(R u118 Z1128 118),(R (R Z5128 u32 32) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2025,(R Z5992 u92 92),Z2025,Z2025⟩,⟨(R u56 (R Z2864 u54 54) 56),Z7263,(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩,⟨⟨Z344,(R (R Z4708 u112 112) u127 127),Z344,Z344⟩,⟨Z1326,(R Z5237 u32 32),Z1326,Z1326⟩,⟨(R u43 Z2223 43),Z6306,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3092,Z7566,Z3092,Z3092⟩⟩,⟨⟨Z512,Z4876,Z512,Z512⟩,⟨(R u93 Z1518 93),(R Z5380 u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2332 45),Z6522,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3376,Z7786,Z3376,Z3376⟩⟩,⟨⟨(R Z904 u22 22),(R Z5015 u32 32),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1838,(R Z5699 u112 112),Z1838,Z1838⟩,⟨(R u56 Z2645 56),(R Z6843 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z5057 u78 78),Z971,Z971⟩,⟨Z1880,(R Z5777 u32 32),Z1880,Z1880⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6912,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z191,Z4204,Z191,Z191⟩,⟨(R u23 Z1161 23),(R Z5162 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2060,Z6066,Z2060,Z2060⟩,⟨Z2975,(R Z7434 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z367 16),(R Z4756 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1381,(R Z5271 u32 32),Z1381,Z1381⟩,⟨(R u43 Z2244 43),Z6366,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3182 u54 54),(R (R Z7651 u88 88) u92 92),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z593,(R (R Z4916 u78 78) u112 112),Z593,Z593⟩,⟨Z1591,(R (R (R Z5472 u22 22) u32 32) u127 127),Z1591,Z1591⟩,⟨(R u49 Z2491 49),Z6590,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R (R Z5078 u32 32) u78 78),Z997,Z997⟩,⟨Z1950,(R Z5823 u112 112),Z1950,Z1950⟩,⟨(R (R u118 Z2782 118) u120 120),Z7035,(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z247,(R Z4452 u112 112),Z247,Z247⟩,⟨(R Z1279 u29 29),(R (R Z5182 u78 78) u127 127),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2102,Z6126,Z2102,Z2102⟩,⟨Z2995,Z7478,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z414 1),Z4776,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1417,Z5292,Z1417,Z1417⟩,⟨(R u45 Z2299 45),Z6418,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3265,(R Z7687 u88 88),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z682 16),(R Z4936 u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5610 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z6708,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5097 u22 22) u78 78) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u118 Z1983 118),Z5956,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u56 Z2845 56),Z7206,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z300,(R Z4604 u112 112),Z300,Z300⟩,⟨Z1314,(R Z5209 u22 22),Z1314,Z1314⟩,⟨Z2202,Z6202,Z2202,Z2202⟩,⟨Z3067,(R Z7526 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z489,(R Z4844 u112 112),Z489,Z489⟩,⟨(R u93 Z1503 93),(R (R Z5322 u22 22) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2320 109),(R Z6472 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R Z7747 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4965 u22 22) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1781,(R Z5663 u32 32),Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R Z6796 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩⟩,⟨⟨⟨Z173,(R Z4128 u78 78),Z173,Z173⟩,⟨(R u118 Z1139 118),(R Z5132 u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2035,Z6008,Z2035,Z2035⟩,⟨(R u49 Z2902 49),Z7286,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z350 u87 87),Z4734,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1341,(R Z5242 u112 112),Z1341,Z1341⟩,⟨(R u107 Z2227 107),Z6316,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3102 u92 92),(R Z7596 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4889 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z5402 u127 127),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2336 45),(R Z6534 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,Z7802,Z3417,Z3417⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z5020 u32 32) u127 127),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1849,(R Z5754 u32 32),Z1849,Z1849⟩,⟨Z2662,Z6857,Z2662,Z2662⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5063 u32 32) u78 78),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1886,(R (R (R Z5782 u32 32) u112 112) u127 127),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z6947 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1167 23),(R (R Z5167 u78 78) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2066 56),Z6090,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2982,Z7443,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z371 16),(R Z4761 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1386,(R (R Z5276 u32 32) u127 127),Z1386,Z1386⟩,⟨(R u43 Z2248 43),Z6382,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u118 Z3189 118),(R Z7659 u88 88),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4921,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1604,(R (R Z5483 u22 22) u112 112),Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z6600,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R Z5082 u78 78),Z1001,Z1001⟩,⟨Z1965,(R Z5838 u112 112),Z1965,Z1965⟩,⟨Z2787,Z7098,Z2787,Z2787⟩⟩,⟨⟨(R Z271 u22 22),(R Z4496 u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u93 Z1287 93),(R (R Z5191 u78 78) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6138,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3005 43),Z7488,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4781,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R Z5297 u127 127),Z1427,Z1427⟩,⟨(R u45 Z2307 45),Z6438,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3270,(R Z7696 u92 92),Z3270,Z3270⟩⟩,⟨⟨Z696,Z4946,Z696,Z696⟩,⟨Z1754,(R Z5615 u32 32),Z1754,Z1754⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6719 u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5115 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u118 Z1988 118),Z5974,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u56 Z2849 56),(R (R Z7228 u88 88) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u23 Z314 23),Z4644,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1318,(R Z5214 u22 22),Z1318,Z1318⟩,⟨Z2206,Z6226,Z2206,Z2206⟩,⟨Z3075,Z7534,Z3075,Z3075⟩⟩,⟨⟨Z501,(R Z4861 u32 32),Z501,Z501⟩,⟨(R u93 Z1507 93),(R Z5353 u32 32),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2324 109),(R Z6486 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z7762 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z788 16),(R Z4992 u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u107 Z1815 107),(R (R Z5667 u32 32) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3680⟩⟩,⟨⟨⟨Z178,(R Z4144 u78 78),Z178,Z178⟩,⟨(R u23 Z1149 23),(R (R Z5137 u78 78) u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2046,Z6026,Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R Z7401 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,(R Z4741 u32 32),Z354,Z354⟩,⟨Z1351,(R Z5248 u32 32),Z1351,Z1351⟩,⟨(R u107 Z2232 107),Z6332,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3108 45),Z7611,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4902 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1549 93),(R Z5410 u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2360 109),(R Z6550 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,Z7817,Z3452,Z3452⟩⟩,⟨⟨Z923,(R Z5031 u112 112),Z923,Z923⟩,⟨Z1858,(R Z5759 u32 32),Z1858,Z1858⟩,⟨Z2669,Z6872,Z2669,Z2669⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z989,(R Z5067 u78 78),Z989,Z989⟩,⟨Z1890,Z5789,Z1890,Z1890⟩,⟨(R u118 Z2768 118),(R Z6973 u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4244,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1174 23),(R Z5172 u78 78),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2076,Z6100,Z2076,Z2076⟩,⟨Z2986,(R Z7451 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z386,(R Z4766 u78 78),Z386,Z386⟩,⟨Z1404,(R Z5280 u112 112),Z1404,Z1404⟩,⟨(R u43 Z2252 43),Z6398,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u118 Z3202 118),(R Z7667 u88 88),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z618,(R Z4927 u32 32),Z618,Z618⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5500 u22 22) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R (R Z5087 u78 78) u127 127),Z1006,Z1006⟩,⟨Z1970,(R Z5855 u112 112),Z1970,Z1970⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7125,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z277,(R Z4568 u32 32),Z277,Z277⟩,⟨(R Z1304 u81 81),Z5196,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2175,Z6174,Z2175,Z2175⟩,⟨(R u107 Z3033 107),(R Z7503 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z463,(R Z4794 u112 112),Z463,Z463⟩,⟨(R Z1434 u32 32),(R Z5302 u127 127),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2311 45),(R Z6450 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u56 Z3278 56),Z7731,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z764,(R (R Z4956 u22 22) u32 32),Z764,Z764⟩,⟨Z1770,(R Z5633 u112 112),Z1770,Z1770⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6736 u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3620⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,⟨(R u93 Z1077 93),(R (R Z5122 u78 78) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2018,(R Z5982 u88 88),Z2018,Z2018⟩,⟨(R u56 Z2859 56),(R Z7248 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z331,Z4684,Z331,Z331⟩,⟨Z1322,(R Z5219 u22 22),Z1322,Z1322⟩,⟨(R u43 Z2213 43),Z6296,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3080,Z7545,Z3080,Z3080⟩⟩,⟨⟨(R Z508 u78 78),(R Z4866 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1514 93),(R Z5375 u32 32),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2328 109),Z6498,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,Z7775,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5001 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5675 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6824 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨Z182,(R Z4164 u78 78),Z182,Z182⟩,⟨(R u23 Z1153 23),(R (R Z5151 u32 32) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2051,Z6044,Z2051,Z2051⟩,⟨Z2958,Z7410,Z2958,Z2958⟩⟩,⟨⟨(R u16 Z358 16),(R Z4746 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1355 u92 92),Z5252,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2236 107),Z6348,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7633 u88 88) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4906 u22 22) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1556,(R (R Z5444 u22 22) u32 32),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6562 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3464,Z7835,Z3464,Z3464⟩⟩,⟨⟨(R Z931 u81 81),Z5044,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1867,(R (R Z5767 u32 32) u127 127),Z1867,Z1867⟩,⟨(R Z2676 u120 120),Z6883,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z941 23),(R (R Z5050 u112 112) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1877,(R (R Z5773 u32 32) u127 127),Z1877,Z1877⟩,⟨Z2681,Z6902,Z2681,Z2681⟩⟩,⟨⟨Z188,(R (R Z4188 u78 78) u127 127),Z188,Z188⟩,⟨(R u23 Z1158 23),(R Z5158 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u56 Z2057 56),(R Z6054 u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2968,(R Z7429 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u16 Z364 16),(R Z4752 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1361,(R Z5268 u32 32),Z1361,Z1361⟩,⟨(R u107 Z2241 107),Z6358,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3179 u54 54),(R (R Z7646 u88 88) u92 92),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z579,(R Z4913 u78 78),Z579,Z579⟩,⟨Z1572,(R (R Z5467 u22 22) u32 32),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6578,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3491,Z7852,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z994,(R (R Z5073 u22 22) u78 78),Z994,Z994⟩,⟨(R u109 Z1931 109),(R Z5809 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 Z2779 118),Z7026,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4352 u22 22) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R (R Z5178 u78 78) u112 112),Z1254,Z1254⟩,⟨(R (R Z2099 u112 112) u120 120),Z6118,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2992,Z7459,Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4772,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1411 u92 92),(R Z5287 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6410 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3236,(R Z7679 u88 88),Z3236,Z3236⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4932 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5593 u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2518 113),Z6682,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R (R Z5094 u22 22) u78 78),Z1019,Z1019⟩,⟨Z1980,(R (R Z5868 u112 112) u127 127),Z1980,Z1980⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7144,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4592,Z292,Z292⟩,⟨Z1311,(R Z5203 u112 112),Z1311,Z1311⟩,⟨Z2180,Z6190,Z2180,Z2180⟩,⟨Z3052,(R Z7511 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z480,(R Z4828 u32 32),Z480,Z480⟩,⟨(R u93 Z1497 93),(R Z5311 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z6462 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z7739 u92 92),(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z776,(R (R Z4961 u22 22) u112 112),Z776,Z776⟩,⟨Z1778,(R (R Z5646 u112 112) u127 127),Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩⟩,⟨⟨⟨Z166,Z4116,Z166,Z166⟩,⟨(R u118 Z1130 118),(R Z5129 u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2026,Z5994,Z2026,Z2026⟩,⟨(R u56 Z2865 56),Z7264,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4728 u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨(R u43 Z2224 43),(R Z6310 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3099,(R Z7569 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u43 Z519 43),(R Z4878 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,(R (R Z5381 u32 32) u127 127),Z1519,Z1519⟩,⟨(R u45 Z2333 45),Z6526,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,Z7788,Z3378,Z3378⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z5016 u32 32) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1840,(R Z5700 u112 112),Z1840,Z1840⟩,⟨(R u56 Z2646 56),(R Z6847 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R (R Z5058 u22 22) u78 78),Z972,Z972⟩,⟨Z1882,(R (R Z5778 u32 32) u127 127),Z1882,Z1882⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6916,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z192,Z4208,Z192,Z192⟩,⟨(R u23 Z1163 23),(R Z5163 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2061 56),Z6068,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2976,Z7435,Z2976,Z2976⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4758 u32 32) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1382,(R (R Z5272 u32 32) u112 112),Z1382,Z1382⟩,⟨(R u43 Z2245 43),Z6368,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3184 u54 54),(R Z7654 u88 88),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z606,(R Z4918 u78 78),Z606,Z606⟩,⟨(R u23 Z1592 23),(R Z5474 u22 22),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2496 49),Z6592,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R Z5079 u78 78),Z998,Z998⟩,⟨Z1956,(R Z5829 u112 112),Z1956,Z1956⟩,⟨(R (R u118 Z2783 118) u120 120),Z7036,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z262,Z4464,Z262,Z262⟩,⟨(R u93 Z1281 93),(R (R Z5184 u78 78) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6130 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2996,Z7481,Z2996,Z2996⟩⟩,⟨⟨(R u1 Z420 1),Z4777,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1421,(R Z5293 u112 112),Z1421,Z1421⟩,⟨(R u45 Z2300 45),Z6422,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u56 Z3266 56),(R Z7688 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4937 u22 22),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5611 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6710,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5099 u22 22) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u118 Z1985 118),Z5960,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u56 Z2846 56),Z7214,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u23 Z308 23),Z4616,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1315,(R Z5210 u22 22),Z1315,Z1315⟩,⟨Z2203,Z6210,Z2203,Z2203⟩,⟨Z3070,(R Z7530 u92 92),Z3070,Z3070⟩⟩,⟨⟨Z495,Z4846,Z495,Z495⟩,⟨(R u93 Z1504 93),(R Z5324 u22 22),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2321 109),(R Z6476 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,(R Z7754 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z782 16),(R Z4981 u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1782,(R Z5664 u32 32),Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6797,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3674⟩⟩,⟨⟨⟨Z174,(R (R Z4131 u22 22) u78 78),Z174,Z174⟩,⟨(R u118 Z1140 118),(R (R Z5133 u78 78) u112 112),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R u113 Z2921 113),Z7291,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4736 u22 22),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1342,Z5244,Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z6318,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3103 u92 92),Z7597,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4895 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z5403 u112 112),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 Z2337 45),(R Z6542 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3432,Z7805,Z3432,Z3432⟩⟩,⟨⟨Z920,Z5023,Z920,Z920⟩,⟨Z1850,(R Z5755 u32 32),Z1850,Z1850⟩,⟨Z2663,Z6862,Z2663,Z2663⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R Z5064 u78 78),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1887,(R Z5786 u32 32),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z6949 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4228,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1170 23),(R Z5169 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2067,Z6092,Z2067,Z2067⟩,⟨Z2983,(R Z7444 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z372,(R Z4762 u78 78),Z372,Z372⟩,⟨Z1397,Z5277,Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z6390,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u118 Z3195 118),(R Z7661 u88 88),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4922 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1610 93),(R (R Z5489 u22 22) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2507 113),Z6634,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R (R Z5083 u78 78) u112 112),Z1002,Z1002⟩,⟨(R Z1966 u54 54),(R Z5845 u112 112),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R Z7108 u88 88) u92 92),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4556 u32 32),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u93 Z1292 93),(R (R Z5192 u78 78) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6152,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z7492,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4782,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R Z5298 u112 112),Z1428,Z1428⟩,⟨(R u45 Z2308 45),Z6440,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u56 Z3272 56),Z7702,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z724,(R Z4947 u112 112),Z724,Z724⟩,⟨Z1755,(R (R Z5616 u32 32) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6721 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z5117 u32 32) u78 78),Z1042,Z1042⟩,⟨(R u118 Z1989 118),Z5976,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u56 Z2850 56),(R Z7229 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4648 u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1319,(R Z5215 u22 22),Z1319,Z1319⟩,⟨(R u43 Z2210 43),Z6230,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3076,Z7536,Z3076,Z3076⟩⟩,⟨⟨Z505,(R Z4862 u32 32),Z505,Z505⟩,⟨(R u93 Z1509 93),(R Z5358 u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2325 109),(R Z6490 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7767 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z790 16),Z4996,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u107 Z1818 107),(R Z5669 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3683⟩⟩,⟨⟨⟨Z179,(R (R Z4152 u32 32) u78 78),Z179,Z179⟩,⟨(R u23 Z1150 23),(R (R Z5148 u32 32) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2047,Z6028,Z2047,Z2047⟩,⟨(R u113 Z2937 113),Z7402,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4743,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1352,Z5249,Z1352,Z1352⟩,⟨(R u107 Z2233 107),Z6338,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3137 109),Z7622,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4903 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1550 93),(R (R Z5411 u112 112) u127 127),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2361 109),(R Z6552 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,Z7822,Z3460,Z3460⟩⟩,⟨⟨Z924,Z5036,Z924,Z924⟩,⟨Z1862,(R Z5761 u32 32),Z1862,Z1862⟩,⟨Z2670,Z6873,Z2670,Z2670⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R (R Z5068 u78 78) u112 112),Z990,Z990⟩,⟨(R u45 Z1892 45),(R Z5791 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 Z2769 118),(R Z6976 u88 88),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4248,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1207 23),(R (R Z5173 u78 78) u112 112),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2079,Z6102,Z2079,Z2079⟩,⟨Z2987,(R Z7452 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z392,(R (R Z4767 u78 78) u127 127),Z392,Z392⟩,⟨(R Z1407 u92 92),Z5282,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z6400,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3207,(R Z7672 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u45 Z622 45),Z4928,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z5501 u22 22) u112 112),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2512 113),Z6666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R (R Z5089 u22 22) u78 78),Z1007,Z1007⟩,⟨(R u118 Z1972 118),(R (R Z5856 u112 112) u127 127),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u23 Z2807 23),(R Z7131 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z283,(R (R Z4572 u32 32) u112 112),Z283,Z283⟩,⟨Z1307,(R Z5198 u32 32),Z1307,Z1307⟩,⟨Z2176,Z6178,Z2176,Z2176⟩,⟨(R u107 Z3035 107),(R Z7505 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z471,(R (R Z4803 u22 22) u32 32),Z471,Z471⟩,⟨(R Z1435 u32 32),(R Z5304 u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2312 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3281 56),Z7732,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4957 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1771,(R Z5638 u112 112),Z1771,Z1771⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6739,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3635⟩⟩,⟨⟨⟨Z160,Z4096,Z160,Z160⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z5124 u78 78),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2020,(R Z5984 u88 88),Z2020,Z2020⟩,⟨(R u56 Z2860 56),(R Z7256 u92 92),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z333,Z4688,Z333,Z333⟩,⟨Z1323,(R Z5220 u22 22),Z1323,Z1323⟩,⟨(R u43 Z2214 43),Z6298,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3083,Z7552,Z3083,Z3083⟩⟩,⟨⟨Z509,(R (R Z4867 u32 32) u127 127),Z509,Z509⟩,⟨(R u93 Z1515 93),(R Z5376 u32 32),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2329,Z6506,Z2329,Z2329⟩,⟨Z3372,Z7781,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5012 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5682 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6828 u88 88),Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨Z184,(R Z4168 u78 78),Z184,Z184⟩,⟨(R u23 Z1154 23),(R (R (R Z5152 u32 32) u78 78) u112 112),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u56 Z2052 56),Z6046,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2959,Z7422,Z2959,Z2959⟩⟩,⟨⟨Z359,Z4748,Z359,Z359⟩,⟨(R Z1356 u92 92),(R Z5253 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2237 107),Z6350,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7634 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R Z4908 u78 78),Z559,Z559⟩,⟨Z1558,(R (R Z5449 u22 22) u112 112),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6566 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3465,Z7836,Z3465,Z3465⟩⟩,⟨⟨(R Z932 u81 81),Z5045,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1869,(R Z5768 u32 32),Z1869,Z1869⟩,⟨(R Z2677 u120 120),(R Z6889 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29154 ok29154)
