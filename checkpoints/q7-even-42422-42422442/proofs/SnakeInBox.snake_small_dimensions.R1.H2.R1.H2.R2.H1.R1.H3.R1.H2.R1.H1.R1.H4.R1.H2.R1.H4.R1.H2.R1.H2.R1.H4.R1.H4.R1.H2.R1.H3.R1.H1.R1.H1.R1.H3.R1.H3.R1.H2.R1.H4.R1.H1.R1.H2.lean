import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s37405 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8560172059089269456956) (lf 57349)) (node (lf 8412490009117514285188) (lf 864777994168942620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 950340894765252622) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 765699907515662356) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342520455) (lf 3473785) (lf 11342520455) (lf 11342520455)) (node (lf 3020201997) (lf 1135043453861691420) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 15839420524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 855774099891798052) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394321764490) (lf 1008900885470511148) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852236857) (lf 7822284270745919422504) (lf 7852236857) (lf 7852236857)) (node (lf 8117540287063797563540) (lf 9002839845076273135624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028069) (lf 8707628904894762926116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139145) (lf 1144052856904466556) (lf 14564139145) (lf 14564139145)) (node (lf 139650863194270) (lf 9371846814931498893376) (lf 139650863194270) (lf 139650863194270)) (node (lf 1728667) (lf 8560090967907697573900) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 104465013653546) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3375437) (lf 130855037943876) (lf 1335443)) (node (lf 3825541159) (lf 1116985074618007580) (lf 3825541159) (lf 3825541159)) (node (lf 15772262603) (lf 116011094507580) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 105563719991326) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 6567680476157833232392) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484301) (lf 801734202898137130) (lf 16980484301) (lf 16980484301))) (node (node (lf 114908697059469) (lf 16644595832) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711688377) (lf 113261241024556) (lf 16711688377) (lf 16711688377)) (node (lf 1777875) (lf 6051171644292049518604) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 8560136017098110894116) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164980977407000588) (lf 7084261372214724771856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 8707745985290935238668) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 8707691962986127622194) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 16643981340) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 1062965521542905892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500509225) (lf 7674647256766074994708) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000833945388945089052676) (lf 1597468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 516111) (lf 9371810767442782191646) (lf 516111) (lf 516111)) (node (lf 15101206735) (lf 855771899257929736) (lf 15101206735) (lf 15101206735)) (node (lf 17114718415) (lf 936849888300892216) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 16845791403) (lf 139650862661696) (lf 16845791403) (lf 16845791403)) (node (lf 5973385289) (lf 8707529812508821061644) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933528) (lf 8560090982201348735014) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191075032088930599054) (lf 105562780467216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 9298276018015710412876) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 738678309348737038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 8781695112063214223410) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 1144024264971190300) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 14161428530) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016073) (lf 104463537258516) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828891447050372) (lf 900809546275553310) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369129474045837328) (lf 9298275992726942973982) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 1062963872007028816) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 954876381639639118) (lf 10671546503) (lf 10671546503)) (node (lf 8389107741) (lf 123159530176596) (lf 8389107741) (lf 8389107741)) (node (lf 1007709) (lf 6936714439023520940044) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 129753513033766) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1004400582565707784) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 6936804512115580141582) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8560172056890246201400) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 114361826410556) (lf 1106053)) (node (lf 10847144904496058220550) (lf 954849988058529820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 116009215361044) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 1044923084413141012) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342520453) (lf 3375485) (lf 11342520453) (lf 11342520453)) (node (lf 7315234829) (lf 7084306415907579953182) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967695) (lf 5239505895649074839560) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 1062939682751217700) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 4093943829) (lf 9150503887250951602216) (lf 4093943829) (lf 4093943829)) (node (lf 729171) (lf 7674692286165279014920) (lf 729171) (lf 729171)) (node (lf 9298276040563618513108) (lf 7674647265562168016932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 972878684649324680) (lf 9663905808) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362575929) (lf 9298077853035035983936) (lf 4362575929) (lf 4362575929)) (node (lf 9224371956932425629850) (lf 8560117989505461846028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703804) (lf 8560226092389193351210) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 872488965) (lf 3539277) (lf 134154378182736) (lf 872488965)) (node (lf 57728185999399) (lf 900814488306286620) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 134151156957267) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 6936723450620822208532) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 116558836432926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 6051198663690790535176) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 1044928582776586282) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417976457) (lf 17047249022) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819341483) (lf 138550008840236) (lf 12819341483) (lf 12819341483)) (node (lf 1777815) (lf 7674485122781442850828) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 8707718976887310499876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038557708) (lf 9297870661063897497616) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1663171) (lf 9372081002112122585152) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 114358605185036) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 103366038880306) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 918839882200645660) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 14161313828) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196222757367775272) (lf 6936804515414115024916) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81000834017453136398098436) (lf 112161125400604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449436199) (lf 9298059819944828796958) (lf 7449436199) (lf 7449436199)) (node (lf 14027432137) (lf 1098966279136378888) (lf 14027432137) (lf 14027432137)) (node (lf 16040960209) (lf 855787294031331388) (lf 16040960209) (lf 16040960209))) (node (node (lf 5704491029) (lf 927851487487967304) (lf 5704491029) (lf 5704491029)) (node (lf 1126004373065121946) (lf 138551887888456) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8120901705) (lf 765699906978791436) (lf 8120901705) (lf 8120901705)) (node (lf 1121531562716496056) (lf 7010591501604692099110) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8191210140077751713934) (lf 116557896908816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 9298167932724164952142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 846764700405825550) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 9003074055346641010738) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1062972119954849848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 9002947938064399990804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094107699) (lf 105564391079976) (lf 4094107699) (lf 4094107699)) (node (lf 64327135043605) (lf 7231889363602151653384) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 15570567272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805764233) (lf 1117009268907638868) (lf 10805764233) (lf 10805764233)) (node (lf 16980091053) (lf 136354475212896) (lf 16980091053) (lf 16980091053)) (node (lf 1007643) (lf 90169349013516) (lf 1007643) (lf 1007643)) (node (lf 2056427) (lf 8560090984400371990570) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 8265060158517142978576) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 116009215295500) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 7674692289463813898254) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9002947957855609290808) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 130854501072956) (lf 1597573)) (node (lf 1035920284480454790) (lf 1144001175226662940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560226109437932765320) (lf 1062965520469164052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 6272631656766815633428) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261177481) (lf 3506557) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723149) (lf 7822176178857304195102) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297862) (lf 6567671468958578475016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 801732003874881574) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957263) (lf 13691805772) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950965997588) (lf 9150512894450206359592) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 680007) (lf 107761266884616) (lf 680007) (lf 680007)) (node (lf 1135041812513980628) (lf 6936804524210208047140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080612379) (lf 927820693310242832) (lf 2080612379) (lf 2080612379)) (node (lf 106115691389089) (lf 9150512907644345892928) (lf 106115691389089) (lf 106115691389089)) (node (lf 8389402717) (lf 7231970430594467725324) (lf 8389402717) (lf 8389402717)) (node (lf 1139544861982818492) (lf 127554758180906) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 134156391448686) (lf 1409392645)) (node (lf 7046766629) (lf 1116987273641295900) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162629) (lf 1826976) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 7231889370199221420052) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 900827137522073616) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 139648580960286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396576851988690042896) (lf 9002677715489687502856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1957999) (lf 828760198708920370) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 927847087293972544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041819) (lf 9150539918246993887276) (lf 12685041819) (lf 12685041819)) (node (lf 1827015) (lf 78074720927756) (lf 1827015) (lf 1827015)) (node (lf 13872496543862660726840) (lf 127554355527716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399830) (lf 9150341744470226436112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 9298086864632337252424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 130851279847436) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 8560172053591711318066) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1116998268757737500) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 14966636582) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 8707691946493453205524) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743109) (lf 123158389325852) (lf 95117487743109) (lf 95117487743109)) (node (lf 368657) (lf 9298077834343338311710) (lf 368657) (lf 368657)) (node (lf 14027432081) (lf 6789140484234552836104) (lf 14027432081) (lf 14027432081)) (node (lf 15973843176) (lf 1062952876890751036) (lf 15973843176) (lf 15973843176))) (node (node (lf 116558232961156) (lf 1135017070347386952) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575917) (lf 136353133035596) (lf 4362575917) (lf 4362575917)) (node (lf 1777877) (lf 882793497290637324) (lf 1777877) (lf 1777877)) (node (lf 8389615731) (lf 103365233573926) (lf 8389615731) (lf 8389615731))) (node (node (lf 106113677910161) (lf 139647641436176) (lf 106113677910161) (lf 106113677910161)) (node (lf 5302198343) (lf 9298167936022699835476) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976714764448) (lf 10738581518) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473693) (lf 7231970454783723536440) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 1117005965339246620) (lf 7315234859) (lf 7315234859)) (node (lf 1695823) (lf 14966816828) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 9003074038853966594068) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 1135014319085289502) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094058533) (lf 116559507521576) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726246480931749908) (lf 7231925392399170682888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867093) (lf 6789149506826970382372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416458901) (lf 1117015865977405536) (lf 12416458901) (lf 12416458901)) (node (lf 4362592287) (lf 139654620758136) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 6567806579146423091212) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 8560118005998136262698) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 9298086833846011674640) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 1004393985764278284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 7674728318260832927758) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 129754720993336) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 134153170223166) (lf 1597575)) (node (lf 2751782949) (lf 918826688060915740) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 122606553661476) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 7010501419716539875348) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 7527046288075924013086) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 5460875831733246869512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 1044926383753330726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957257) (lf 14228676692) (lf 5435957257) (lf 5435957257)) (node (lf 8120639529) (lf 9298275998224501112872) (lf 8120639529) (lf 8120639529)) (node (lf 974919) (lf 129751499767816) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 8707691955289546227748) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269907) (lf 1143993478645252112) (lf 1269907) (lf 1269907)) (node (lf 106115624304800) (lf 9150539929242110165056) (lf 106115624304800) (lf 106115624304800)) (node (lf 6241820701) (lf 103363488743436) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544365527102) (lf 6936804531906789441586) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 13690830876) (lf 3825541129) (lf 3825541129)) (node (lf 100344827939109294114947140) (lf 1004406082002976804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 93468420816916) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 107212987154460) (lf 42333143965709) (lf 42333143965709)) (node (lf 909355) (lf 7822284265248361283614) (lf 909355) (lf 909355)) (node (lf 114912858316945) (lf 765699906710355976) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718443) (lf 1098976176351641650) (lf 17114718443) (lf 17114718443))) (node (node (lf 936836693155217544) (lf 1008913531800387648) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819259563) (lf 116561118134336) (lf 12819259563) (lf 12819259563)) (node (lf 1630359) (lf 6789068428839538032652) (lf 1630359) (lf 1630359)) (node (lf 136905641238745) (lf 134151425392676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88521357615255) (lf 7379472327789397770256) (lf 88521357615255) (lf 88521357615255)) (node (lf 112713432342661) (lf 9298276015816687157320) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 6936642382528994508814) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 8560226096787239862322) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 927851479636181020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 1044951123972915250) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 8707709960891962720276) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 10940039198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362444841) (lf 9150539910550412492830) (lf 4362444841) (lf 4362444841)) (node (lf 15101206673) (lf 6272640657369000624136) (lf 15101206673) (lf 15101206673)) (node (lf 15839592656) (lf 12751994942) (lf 15839592656) (lf 15839592656))) (node (node (lf 1237139) (lf 1008918479804039244) (lf 1237139) (lf 1237139)) (node (lf 68723839311917) (lf 123159127523406) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711885001) (lf 10738565132) (lf 16711885001) (lf 16711885001)) (node (lf 17114833147) (lf 8781587019075087368230) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100813457) (lf 8265006115321614434320) (lf 15100813457) (lf 15100813457)) (node (lf 13490512007) (lf 9372081032898448162936) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 93468018163726) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 9002857885863061717048) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152083120300038) (lf 3375481) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 1117009263874179100) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465414) (lf 1099005866588143720) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 765702107344224292) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 864783498371137576) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852154917) (lf 139649252048936) (lf 7852154917) (lf 7852154917)) (node (lf 121510330671253) (lf 9002812823478508863496) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 6567806592340562624548) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139157) (lf 1144037463741677664) (lf 14564139157) (lf 14564139157)) (node (lf 12953575583) (lf 7822320312737077985344) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 8707628891700623392780) (lf 2056415) (lf 2056415)) (node (lf 139105067245805) (lf 8707709972986590625834) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 125905692598437) (lf 9298275985030361579536) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 1004407179904008204) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 129751902421006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309873) (lf 7674701321951836094524) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 8707746011679214305340) (lf 90117)) (node (lf 1026913085091496068) (lf 900806791724777500) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 122606285078542) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 801728704534691860) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3506553) (lf 13490004103) (lf 13490004103)) (node (lf 7315234853) (lf 1144050653250650140) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967755) (lf 15839518828) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 882795697656070180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394321764486) (lf 1008913530458210348) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825508373) (lf 8265006128515753967656) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 93469494558756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 828750302433935496) (lf 711647907975233552) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581121) (lf 7600977398250670227520) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 8707664920497642422284) (lf 2056395) (lf 2056395)) (node (lf 139104664395965) (lf 7674728333653995716650) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3391821) (lf 134153572876356) (lf 1597587)) (node (lf 2751782921) (lf 1134999473395925020) (lf 2751782921) (lf 2751782921)) (node (lf 13758980235) (lf 122608164274236) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 90169885884436) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 1597475) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 6936615357632695353352) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 828755800662409258) (lf 16980484269) (lf 16980484269))) (node (node (lf 88520417992841) (lf 16912769148) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711622825) (lf 116559775957036) (lf 16711622825) (lf 16711622825)) (node (lf 1827033) (lf 6272532573176966791180) (lf 1827033) (lf 1827033)) (node (lf 1144050661371822310) (lf 8707709969688055742500) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10478164998020038606868) (lf 7379409277394614468624) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 9371954901322555981888) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 8781532961585907662860) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443547838) (lf 9002839868166017318962) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 16912449564) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 1062972118612672548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757368004680) (lf 8707664924895688933396) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017446539126980612) (lf 105564055535644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 909375) (lf 7527172388865490616350) (lf 909375) (lf 909375)) (node (lf 123709085573265) (lf 936836692550746120) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 1044936279357980728) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295240175770) (lf 116561655005256) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8120901717) (lf 9002677717688710758412) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933496) (lf 9002812839971183280166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843104918) (lf 109960827043856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 9372062994310682837068) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 747685508603494414) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326221) (lf 9003056040948131495986) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 927853678659469340) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 14966734898) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712016041) (lf 8707745989688981749780) (lf 16712016041) (lf 16712016041))) (node (node (lf 918828891648401540) (lf 900827138461597726) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 9372062969021915398174) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 13959954512) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805764245) (lf 1008922871206674467) (lf 10805764245) (lf 10805764245)) (node (lf 68723570745373) (lf 136353669906516) (lf 68723570745373) (lf 68723570745373)) (node (lf 761883) (lf 7231862344203410636812) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 134151559610406) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 7600959357463881646096) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1044957718224109576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 8781478919489890746382) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 9002893914660080746552) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 127555966140476) (lf 1138821)) (node (lf 127004935774343) (lf 1008893184392282140) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 122606285127700) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1062937482922655764) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 33538124849165) (lf 7379454321087469649950) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 5460866824533992112136) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429720636300764741676) (lf 1098968479770247204) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140973581) (lf 13423108168) (lf 1140973581) (lf 1140973581)) (node (lf 7852236837) (lf 9298077839840896450600) (lf 7852236837) (lf 7852236837)) (node (lf 729159) (lf 8560136001704948105224) (lf 729159) (lf 729159)) (node (lf 1135043461982863588) (lf 8707664933691781955620) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 972878685320429704) (lf 864770297587531792) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187619047702584) (lf 9371864829330008408128) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 8707691942095406694412) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 114360618450986) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 129757942218856) (lf 1409359877)) (node (lf 57727112241161) (lf 918828887084204060) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 134154579869812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 91269397528596) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 1062944631225090188) (lf 123155906297886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 6272559592575707807752) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 1062942981286101034) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697043081) (lf 900825489529700416) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819341467) (lf 139649520484396) (lf 12819341467) (lf 12819341467)) (node (lf 1728711) (lf 8559928838321111941132) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164280) (lf 104464611000356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 9371657637358869921808) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9150503904843137646664) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 127552744914956) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 8560145031993947045938) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 927847081589604380) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 14966620196) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757233557544) (lf 7231952420594004721684) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 95117487743115) (lf 112163272884252) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600039) (lf 9371846796239801221150) (lf 7449600039) (lf 7449600039)) (node (lf 114912724066449) (lf 10738532360) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040927441) (lf 882808891795603516) (lf 16040927441) (lf 16040927441))) (node (node (lf 10182981046450943836164) (lf 954873085252239432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126003272882405530) (lf 139651399532616) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101272277) (lf 801728703997820940) (lf 15101272277) (lf 15101272277)) (node (lf 1121530463204868280) (lf 8560118003799113007142) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805829777) (lf 123154966773776) (lf 10805829777) (lf 10805829777)) (node (lf 8412670170696942895236) (lf 9298276019115222040654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709622460577) (lf 936836692953399310) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 129754318340146) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251173) (lf 1144026463994478620) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898132620) (lf 14966784056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 114359142055956) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301739535) (lf 954870333990141982) (lf 5301739535) (lf 5301739535)) (node (lf 3825623077) (lf 109962437656616) (lf 3825623077) (lf 3825623077)) (node (lf 102762974726248130400632900) (lf 7674611221371986198536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 15839002732) (lf 2007157) (lf 2007157))) (node (node (lf 12416458903) (lf 1135023667417153620) (lf 12416458903) (lf 12416458903)) (node (lf 139101174472877) (lf 138553498501216) (lf 139101174472877) (lf 139101174472877)) (node (lf 104576584825608356753915930) (lf 6789149493632830849036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 8707664936990316838954) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 9150503874056812068880) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 122606285062156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 103363622961166) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 114361557975096) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 134153036005436) (lf 1138823)) (node (lf 1035920284480454790) (lf 11274616860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262138234951729288) (lf 1062972117538930708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 6567779561946705330196) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490266249) (lf 3539325) (lf 13490266249) (lf 13490266249)) (node (lf 103915460059301) (lf 8264898036627138740254) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 6936606350433440595976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726093) (lf 828753601639153702) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 13825761358) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 9150593959243499175976) (lf 1515577) (lf 1515577)) (node (lf 679959) (lf 114358336749576) (lf 679959) (lf 679959)) (node (lf 1135043461982748884) (lf 7010591500505180471332) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10671579283) (lf 1008885487810871312) (lf 10671579283) (lf 10671579283)) (node (lf 106115557171361) (lf 9298086860234290741312) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510321693) (lf 7674692288364302270476) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 129753781469226) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 1144008871808172060) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1004393987374891044) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 8560054943508725055508) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 918841536031588368) (lf 24740957888523) (lf 24740957888523)) (node (lf 352295) (lf 7379562407478526738462) (lf 352295) (lf 352295)) (node (lf 114912858317001) (lf 81372987424776) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 846774597218435122) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 936828446616682632) (lf 954868685058244672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16845873331) (lf 109964048269376) (lf 16845873331) (lf 16845873331)) (node (lf 2023647) (lf 6051198665889813790732) (lf 2023647) (lf 2023647)) (node (lf 13872496542763149099064) (lf 9003074047650059616292) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399822) (lf 9297915697060171284496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 134149814779916) (lf 1040479) (lf 1040479)) (node (lf 3211529) (lf 8707746006181656166450) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 1135012667535654940) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 14161362986) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 9002839851673342902292) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787525) (lf 136352529055772) (lf 112709673787525) (lf 112709673787525)) (node (lf 532521) (lf 9371864810638310735902) (lf 532521) (lf 532521)) (node (lf 15101206729) (lf 6936714436824497684488) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 1071960076145508412) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 138552156323916) (lf 4362575901) (lf 4362575901)) (node (lf 15101272265) (lf 936836692819181580) (lf 15101272265) (lf 15101272265)) (node (lf 8389615723) (lf 104464745218086) (lf 8389615723) (lf 8389615723))) (node (node (lf 123705863954577) (lf 7379562399781945344016) (lf 123705863954577) (lf 123705863954577)) (node (lf 6912860231) (lf 9372081013107238862932) (lf 6912860231) (lf 6912860231)) (node (lf 1013431976714698912) (lf 90169483231246) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 7674692312553558081592) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 1135020364117164060) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806795) (lf 1062972120357503038) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846266603) (lf 129752305074196) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431687) (lf 1144003926154002462) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094058517) (lf 123156577386536) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771141) (lf 8560090965708674318344) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 6936723459416915230756) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942549) (lf 1135030259721961507) (lf 14563942549) (lf 14563942549)) (node (lf 8523358271) (lf 139654889193596) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 6789167508031340363788) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 8707691958588081111082) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3020234789) (lf 9150539902853831098384) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147973) (lf 950360685840629772) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 9002893891570336563214) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 130854232637496) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 114362363281476) (lf 1204363)) (node (lf 31338833174565) (lf 927833887449874460) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 122606687879206) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 7231862348601457147924) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884139) (lf 7822194193255813709854) (lf 130304812884139) (lf 130304812884139)) (node (lf 1712209) (lf 720654014831771656) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 1062940782262845478) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389073414974177288) (lf 15033720928) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023593) (lf 105564659515436) (lf 66524816023593) (lf 66524816023593)) (node (lf 581655) (lf 130851011411976) (lf 581655) (lf 581655)) (node (lf 17114800375) (lf 8781478931584518651940) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269899) (lf 6198817656675055681552) (lf 1269899) (lf 1269899)) (node (lf 106115624272032) (lf 9298113881832055013440) (lf 106115624272032) (lf 106115624272032)) (node (lf 8389369933) (lf 7674701295563557027852) (lf 8389369933) (lf 8389369933)) (node (lf 14093884494345342271550) (lf 7231952437086679138354) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 7046897705) (lf 13825064988) (lf 7046897705) (lf 7046897705)) (node (lf 100344237589254090412032012) (lf 950363985986175012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 6789203541226405904404) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 107213658325020) (lf 42334217707533) (lf 42334217707533)) (node (lf 516135) (lf 8265006123018195828766) (lf 516135) (lf 516135)) (node (lf 123709085573321) (lf 801728703729385480) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 11946688562) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 1116998271643877440) (lf 3422724115) (lf 3422724115)) (node (lf 12819194011) (lf 123158187999296) (lf 12819194011) (lf 12819194011)) (node (lf 2023575) (lf 6936642381429482881036) (lf 2023575) (lf 2023575)) (node (lf 136905641238713) (lf 8560054953404329705510) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521357615247) (lf 7600833256674315042832) (lf 88521357615247) (lf 88521357615247)) (node (lf 125908377215173) (lf 9372081006510169096264) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089183) (lf 8707529813608332689422) (lf 2089183) (lf 2089183)) (node (lf 3178765) (lf 9002947954557074407474) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1008916274136809500) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323533) (lf 1044957721042681906) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 9002857866071852417044) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 13087522846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020234769) (lf 9298113863140357341214) (lf 3020234769) (lf 3020234769)) (node (lf 8265082710607389065360) (lf 6567788562548890320904) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1990771) (lf 936856485370658884) (lf 1990771) (lf 1990771))) (node (node (lf 1302679) (lf 1117004870861127756) (lf 1302679) (lf 1302679)) (node (lf 68723839311901) (lf 136353267253326) (lf 68723839311901) (lf 68723839311901)) (node (lf 1777865) (lf 6272631652368769122316) (lf 1777865) (lf 1777865)) (node (lf 16980599027) (lf 114360350015526) (lf 16980599027) (lf 16980599027))) (node (node (lf 15101075617) (lf 9150449830861283524624) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 1004384089891045384) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 8560090969007209201678) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 103366441533496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152083120300036) (lf 3408249) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59927477723179) (lf 1117015860944044060) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 1099005867393450088) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 801730904363253796) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 1008913530189774888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852154901) (lf 7379562412976084877352) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206549) (lf 97865662087176) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 6789167521225479897124) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458889) (lf 1135043458626453624) (lf 12416458889) (lf 12416458889)) (node (lf 17114341567) (lf 8265042170506912530496) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 93467883945996) (lf 1826971) (lf 1826971)) (node (lf 139105067245757) (lf 103365502009386) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125905692565637) (lf 9372080975723843518480) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 1098994316951322636) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 134149948997646) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8560145037491505184828) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 107764756545596) (lf 90119)) (node (lf 1026915284114751620) (lf 918821190502694940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 950362884998135822) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852630117) (lf 828750302298963988) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 4094009357) (lf 1144052852273938460) (lf 4094009357) (lf 4094009357)) (node (lf 131405666967751) (lf 16376291444) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 936838893184614436) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 1116999921515298860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204069) (lf 9150449844055423057960) (lf 7852204069) (lf 7852204069)) (node (lf 9002984002601856041108) (lf 7010609499510527197192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641205973) (lf 6789203550022498926628) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972865490509791368) (lf 756683904920027152) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362592317) (lf 8265060184905422045248) (lf 4362592317) (lf 4362592317)) (node (lf 1663131) (lf 9002812825677532119052) (lf 1663131) (lf 1663131)) (node (lf 139104127525053) (lf 8560172049193664806954) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 129756331606096) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1144006672784883740) (lf 7046766631) (lf 7046766631)) (node (lf 15772278987) (lf 116011631378500) (lf 15772278987) (lf 15772278987)) (node (lf 1892455) (lf 6567788569145960087572) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 139651063988259) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 112160789856286) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523123217) (lf 7010402333927667777544) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906480301) (lf 882798996190953514) (lf 15906480301) (lf 15906480301))) (node (node (lf 114908697059465) (lf 16913031292) (lf 114908697059465) (lf 114908697059465)) (node (lf 136352328261800) (lf 123156845821996) (lf 136352328261800) (lf 136352328261800)) (node (lf 1777863) (lf 6936615359831718608908) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 9002857874867945439268) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606860) (lf 7526983229984559317008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 9002893890470824935436) (lf 16980386013) (lf 16980386013)) (node (lf 1148555359906676926) (lf 101167015591986) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 17046683676) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 1071972720797663268) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196222757368004648) (lf 9002812830075578630164) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81000834017453136398098442) (lf 107215269134364) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 909327) (lf 7600959365160463040542) (lf 909327) (lf 909327)) (node (lf 14027448465) (lf 1044923083607834632) (lf 14027448465) (lf 14027448465)) (node (lf 1144045712696983758) (lf 1098979474886524984) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 123158724870216) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288969) (lf 81373255860236) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521802424) (lf 97867675353126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8191210140627843104910) (lf 112159850332176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172896167502018) (lf 9372081008709192351820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348688) (lf 765699907113009166) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375377) (lf 127555295051826) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 1008918473160097820) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132676) (lf 950363987328352312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638012073) (lf 9002893894868871446548) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 918841536971112478) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 9372080983420424912926) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 6567806576947399835656) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 1062977066146562152) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 1008922871206674499) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 138552693194836) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 8707601870102859120652) (lf 1007691) (lf 1007691)) (node (lf 2089211) (lf 6789203553321033809962) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 9298059812248247402512) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 14161084424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 101164599672846) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 107764488110136) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 9003074060844199149628) (lf 1204357)) (node (lf 92370185240710) (lf 1116979577059786780) (lf 92370185240710) (lf 92370185240710)) (node (lf 8560262142083443769540) (lf 1004410478975811604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 1098966279941685268) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342585993) (lf 3416479) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723173) (lf 7527028273677414498334) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 720652915320127496) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 11007164452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140973577) (lf 13423370312) (lf 1140973577) (lf 1140973577)) (node (lf 7852236821) (lf 9371864816135868874792) (lf 7852236821) (lf 7852236821)) (node (lf 974937) (lf 103363220307976) (lf 974937) (lf 974937)) (node (lf 1135043461982863572) (lf 9002812838871671652388) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 972878685320413320) (lf 900799095143366672) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691421881) (lf 7822347334334842257472) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321749) (lf 9002839847275296391180) (lf 6510321749) (lf 6510321749)) (node (lf 1139548160517701820) (lf 8781695107665167712298) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 134155988795496) (lf 2483101701)) (node (lf 3825541157) (lf 927836086473162780) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 134155385176180) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 6567806583544469602324) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 136350046027806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395921) (lf 6789068426640514777096) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127393965) (lf 1098971778305130538) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114909770817677) (lf 900827140743299136) (lf 114909770817677) (lf 114909770817677)) (node (lf 16845889725) (lf 7527172396562072010796) (lf 16845889725) (lf 16845889725)) (node (lf 2023635) (lf 8707502790911056789516) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466033208) (lf 107763145932836) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696870935) (lf 92368640737296) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 9298077857433082495048) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232471756) (lf 9003074034455920082956) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293443) (lf 104465550524466) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 954868679756480540) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 1044957720237375526) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016103) (lf 7674674278363839266836) (lf 16712016103) (lf 16712016103))) (node (node (lf 112709673787531) (lf 116559171977244) (lf 112709673787531) (lf 112709673787531)) (node (lf 368681) (lf 8265060166213724373022) (lf 368681) (lf 368681)) (node (lf 15101206733) (lf 6125057697579801018376) (lf 15101206733) (lf 15101206733)) (node (lf 15906709713) (lf 936852087324147772) (lf 15906709713) (lf 15906709713))) (node (node (lf 14295408787) (lf 1008916280780783688) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372394033306) (lf 116561923440716) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14564368585) (lf 846764700271607820) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 101166210285606) (lf 2056315) (lf 2056315))) (node (node (lf 12953329823) (lf 136349106503696) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 9372081009808703979598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 1071944681774759950) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391773) (lf 130853829984306) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 954876376337989660) (lf 4094009387) (lf 4094009387)) (node (lf 8707854107422429315212) (lf 1062965523153518652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 8707908119275567382548) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301854223) (lf 1008895937332641822) (lf 5301854223) (lf 5301854223)) (node (lf 3825623061) (lf 112161460944936) (lf 3825623061) (lf 3825623061)) (node (lf 102762089264516544363790356) (lf 8560054936911655288840) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131123) (lf 15973220462) (lf 8121131123) (lf 8121131123))) (node (node (lf 12416376969) (lf 1144030864524427348) (lf 12416376969) (lf 12416376969)) (node (lf 138551351550124) (lf 139653010145376) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827037) (lf 8560036924712169029644) (lf 1827037) (lf 1827037)) (node (lf 68727329366077) (lf 9002812842170206535722) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400995) (lf 9298077826646756917264) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 1004392886252634124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 7674701296663068655630) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 8781695115361749106744) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 7674728344649111994430) (lf 1204359)) (node (lf 126455045701766) (lf 864783491727163420) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769480) (lf 14161182740) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 6789140490831622602772) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 9297915704756752678942) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 8559919828922833928200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 846768000148668454) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543145) (lf 9298167911833444024360) (lf 4362543145) (lf 4362543145)) (node (lf 778311) (lf 9003056017858387312648) (lf 778311) (lf 778311)) (node (lf 2023543) (lf 7674674287159932289060) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 1116971880478375952) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304824) (lf 9371873836529263165504) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 8707709956493916209164) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 130853293113386) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 12885426204) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 1004396186398179364) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 8707628896098669903892) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 1008913528579162128) (lf 42333143932939) (lf 42333143932939)) (node (lf 516139) (lf 7527136360068471586846) (lf 516139) (lf 516139)) (node (lf 123709085573325) (lf 738678308946083848) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 936846589766008882) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 936836693155233932) (lf 954870336271843392) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12684976283) (lf 112163071557696) (lf 12684976283) (lf 12684976283)) (node (lf 1826967) (lf 6272559594774731063308) (lf 1826967) (lf 1826967)) (node (lf 136905775554793) (lf 129753378816036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 9371702673355143708688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 9298113886230101524552) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 720657313769357326) (lf 778271) (lf 778271)) (node (lf 3227913) (lf 9002893911361545863218) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 828755251310133384) (lf 1144019866924613660) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 14966669354) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 101165002326036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552868493) (lf 138551552344092) (lf 112711552868493) (lf 112711552868493)) (node (lf 335889) (lf 9150512888952648220702) (lf 335889) (lf 335889)) (node (lf 123709085524113) (lf 8560027915313891016712) (lf 123709085524113) (lf 123709085524113)) (node (lf 15973843152) (lf 1098981673909780540) (lf 15973843152) (lf 15973843152))) (node (node (lf 2080563219) (lf 927853686511222860) (lf 2080563219) (lf 2080563219)) (node (lf 8389140541) (lf 139651667968076) (lf 8389140541) (lf 8389140541)) (node (lf 16711950553) (lf 1062937482385784844) (lf 16711950553) (lf 16711950553)) (node (lf 8523833459) (lf 8560172046994641551398) (lf 8523833459) (lf 8523833459))) (node (node (lf 123708011454623) (lf 7527136352371890192400) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 9298276029010826690656) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976446263456) (lf 91268994875406) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 8560136028093227171896) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1144027563506122780) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 14966833214) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 134150351650836) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 1144021518340046878) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236851) (lf 136350717116456) (lf 7852236851) (lf 7852236851)) (node (lf 134704738771093) (lf 8707664918298619166728) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131109) (lf 8560036937906308562980) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416360585) (lf 1135030259721961539) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956063) (lf 7527172407557188288576) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 6936741460621285212172) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 9002839863767970807850) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 9298113855443775946768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 1004406080392364044) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 107761669537806) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 134152767569976) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 127556503011396) (lf 1335435)) (node (lf 22542605918217) (lf 954855485616750620) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 122607493185586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676901) (lf 7674584206371291693076) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 8264916051025648255006) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 6051171642093026263048) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 1098969579281874982) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526441) (lf 109962706092076) (lf 12953526441) (lf 12953526441)) (node (lf 974871) (lf 134149546344456) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 9002839860469435924516) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 6346391609265000529936) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115490054304) (lf 9371900858127027437632) (lf 106115490054304) (lf 106115490054304)) (node (lf 6241755165) (lf 104463000387596) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 7674674294856513683506) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 14227767324) (lf 7046766601) (lf 7046766601)) (node (lf 100344827885064449117683724) (lf 1004407181514620964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 6936777493816350752788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 107213926793244) (lf 42334217805837) (lf 42334217805837)) (node (lf 319503) (lf 9150449838557864919070) (lf 319503) (lf 319503)) (node (lf 14027448521) (lf 828750301493657608) (lf 14027448521) (lf 14027448521)) (node (lf 17114718439) (lf 846777895753318456) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 10403094675) (lf 10403094675)) (node (lf 16845889707) (lf 136352327729216) (lf 16845889707) (lf 16845889707)) (node (lf 9076798002143725928598) (lf 7231790286609372577804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641107641) (lf 93469628776486) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 105014166282395) (lf 8264916043329066860560) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111478853765) (lf 9298167931624653324364) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 9002677718788222386190) (lf 1826975) (lf 1826975)) (node (lf 3195149) (lf 114361155321906) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962452104) (lf 1117002666804314140) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306960629957) (lf 1062965522482430002) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899561) (lf 103364025614356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 864780749256523806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362444817) (lf 9371900839435329765406) (lf 4362444817) (lf 4362444817)) (node (lf 696403) (lf 6789149491433807593480) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 1062957274937262148) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 1135019269370642508) (lf 1237127) (lf 1237127)) (node (lf 4094009373) (lf 138552290541646) (lf 4094009373) (lf 4094009373)) (node (lf 2040025) (lf 6567779557548658819084) (lf 2040025) (lf 2040025)) (node (lf 16980599019) (lf 9003056034351061729318) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454609) (lf 9298023783451228373008) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893165191) (lf 1004392885984198664) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 8707664921597154050062) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 8560145035292481929272) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9731907719) (lf 3424633) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 1135030259721961500) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 15571083368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 828752502127525924) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 900827139401121836) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094107685) (lf 7527136365566029725736) (lf 4094107685) (lf 4094107685)) (node (lf 134704470204565) (lf 6936804508817045258248) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 6936741473815424745508) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14563942537) (lf 1144050655733727352) (lf 14563942537) (lf 14563942537)) (node (lf 140200686117023) (lf 9150485886046581620800) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 6789203536828359393292) (lf 1728715) (lf 1728715)) (node (lf 139105067180221) (lf 8560145027595900534826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 774711505958748292) (lf 756691601501437980) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119311039013061) (lf 14161117196) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315726437) (lf 738678309751390228) (lf 7315726437) (lf 7315726437)) (node (lf 3506485) (lf 104466221613116) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 8560226102284798001212) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 927828389891653660) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1098994317085540366) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 846764700808478740) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315365933) (lf 92369580261406) (lf 7315365933) (lf 7315365933)) (node (lf 114912858267791) (lf 16376389748) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792478765) (lf 1044925284241702948) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 9298023796645367906344) (lf 7852204053) (lf 7852204053)) (node (lf 9003002017000365523092) (lf 7231970428395444469768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 6936777502612443775012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878685320429716) (lf 774698303697944592) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362592313) (lf 9150503900445091135552) (lf 4362592313) (lf 4362592313)) (node (lf 2056347) (lf 97865930522636) (lf 2056347) (lf 2056347)) (node (lf 1139548161054703836) (lf 107763548586026) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1089541) (lf 3490125) (lf 130855843250256) (lf 1089541)) (node (lf 31338833174537) (lf 11543085084) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 129756533358700) (lf 13893197963) (lf 13893197963)) (node (lf 7449944167) (lf 6789149498030877360148) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 107212047613968) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 113260301500446) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412305) (lf 78074452492296) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 936842191719497770) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114909770817679) (lf 17046986878) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819341491) (lf 136350985551916) (lf 12819341491) (lf 12819341491)) (node (lf 2023641) (lf 7231763265011608305676) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 103365099356196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 9150296708473952649232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 9372062987713613070400) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 107761535320076) (lf 14832804045) (lf 14832804045)) (node (lf 1148553160883421374) (lf 9002857882564526833714) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 900825483422728220) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323595) (lf 1071979317867429924) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282128667113555558440) (lf 97866467393556) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136196747268) (lf 109964249595932) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228210727) (lf 9150485867354883948574) (lf 4228210727) (lf 4228210727)) (node (lf 123709085556937) (lf 1062937482117349384) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960233) (lf 12349341752) (lf 16040960233) (lf 16040960233))) (node (node (lf 1946329093) (lf 918844288233209928) (lf 1946329093) (lf 1946329093)) (node (lf 1126004373065187482) (lf 136352864600136) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8120967257) (lf 738678309214519308) (lf 8120967257) (lf 8120967257)) (node (lf 9187586568371679461560) (lf 6936804525309719674918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843072142) (lf 113259361976336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 9298113889528636407886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 801728704132038670) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 8781713126461723738162) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 1117004865827602460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 1062965522885083192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835670185) (lf 107762072190996) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080514063) (lf 927831144039825438) (lf 2080514063) (lf 2080514063)) (node (lf 133052920774802) (lf 94569274638376) (lf 133052920774802) (lf 133052920774802)) (node (lf 1744981) (lf 7010528434717234380808) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1099005863165591656) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416376981) (lf 1008922877850550356) (lf 12416376981) (lf 12416376981)) (node (lf 16980123837) (lf 139652204838996) (lf 16980123837) (lf 16980123837)) (node (lf 614427) (lf 9002749775282748817420) (lf 614427) (lf 614427)) (node (lf 2056435) (lf 7231925411090868355114) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 9371846788543219826704) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 950340894631034892) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 7231970431693979353102) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 8560226100085774745656) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 129754989428796) (lf 1335429)) (node (lf 126455112851618) (lf 1134993975837704220) (lf 126455112851618) (lf 126455112851618)) (node (lf 7969930299079227113608) (lf 1044957719029415956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 10738630676) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490069641) (lf 3441021) (lf 13490069641) (lf 13490069641)) (node (lf 59926403915789) (lf 7600815249972386922526) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 6124949611188743929864) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944442740780) (lf 765703206855852070) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 44531361898505) (lf 13691543628) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852040213) (lf 7822347321140702724136) (lf 7852040213) (lf 7852040213)) (node (lf 729111) (lf 7674728314962298044424) (lf 729111) (lf 729111)) (node (lf 1117027414004498644) (lf 97867541135396) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269787) (lf 918813493921284112) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 8265069192104676802624) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510321741) (lf 101164465455116) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 9003056036550084984874) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 134156257230956) (lf 4630585349)) (node (lf 2751766537) (lf 1008900880973791260) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710789) (lf 1728672) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 6789167512429386874900) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 8707529810309797806088) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 11409817642) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114909770817673) (lf 918841539252813888) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685041835) (lf 8265096202707324796972) (lf 12685041835) (lf 12685041835)) (node (lf 1728663) (lf 8781289767206029213708) (lf 1728663) (lf 1728663)) (node (lf 113643491687329514818043960) (lf 114360215797796) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960965571011592206) (lf 8264898028930557345808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 9150512912042392404040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 129751768203276) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 7674728338052042227762) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 1008911876090232860) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 14161330214) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 8560117993903508357140) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 116561319460892) (lf 112711552835723) (lf 112711552835723)) (node (lf 532525) (lf 9150503881753393463326) (lf 532525) (lf 532525)) (node (lf 123709085556881) (lf 6567779555349635563528) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723298000) (lf 1044938478381236284) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14295408773) (lf 1117002671837872200) (lf 14295408773) (lf 14295408773)) (node (lf 1548349) (lf 123158993305676) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 855771899526365196) (lf 16711885013) (lf 16711885013)) (node (lf 8523849851) (lf 8560136018197622521894) (lf 8523849851) (lf 8523849851))) (node (node (lf 15100813471) (lf 138548129792016) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 1098966279539032078) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440925) (lf 134152364916786) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020251149) (lf 1008919572671741980) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898083468) (lf 14161510460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 127553281785876) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 1134996726899245086) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852204083) (lf 113260972589096) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632852) (lf 93467615510536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 16375873652) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805747849) (lf 1144030866671910996) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 91268860657676) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 97867943788586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 9371864802941729341456) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 950350790235832332) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990891) (lf 8560145012202737745934) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 9003074058645175894072) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 129755123646526) (lf 1335431)) (node (lf 1384489) (lf 900812289282998300) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 14966489108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 6936714443421567451156) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 76974940848136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 936839992696242214) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435957261) (lf 14228414548) (lf 5435957261) (lf 5435957261)) (node (lf 8120705081) (lf 9371954888128416448552) (lf 8120705081) (lf 8120705081)) (node (lf 778263) (lf 127552476479496) (lf 778263) (lf 778263)) (node (lf 8523817079) (lf 8560118002699601379364) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302683) (lf 1134986279256293392) (lf 1302683) (lf 1302683)) (node (lf 869299194305118368) (lf 8265096213702441074752) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389369941) (lf 9002857861673805905932) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 134151828045866) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 13422362652) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 950362886474530852) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 9002776801278559600660) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 1144021517400522768) (lf 24740957921293) (lf 24740957921293)) (node (lf 352271) (lf 7600923336363444011038) (lf 352271) (lf 352271)) (node (lf 14027448525) (lf 747685508200841224) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 1044932980823097394) (lf 8523735119) (lf 8523735119))) (node (node (lf 936836693155233928) (lf 1008911880586788928) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16845873323) (lf 113262583201856) (lf 16845873323) (lf 16845873323)) (node (lf 2023623) (lf 6567707499954620760076) (lf 2023623) (lf 2023623)) (node (lf 136905775554745) (lf 130852890460196) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86441664369572064459407374) (lf 94567664025616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 9371954905720602493000) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 6789068429939049660430) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 107764085456946) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 918844280247222300) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306960662733) (lf 950363986925699122) (lf 130306960662733) (lf 130306960662733)) (node (lf 16712016101) (lf 7674692292762348781588) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552835717) (lf 139651063988252) (lf 112711552835717) (lf 112711552835717)) (node (lf 532497) (lf 9298086841542593069086) (lf 532497) (lf 532497)) (node (lf 14027399313) (lf 90169080578056) (lf 14027399313) (lf 14027399313)) (node (lf 15973810384) (lf 12617777212) (lf 15973810384) (lf 15973810384))) (node (node (lf 2080563207) (lf 954875284275494988) (lf 2080563207) (lf 2080563207)) (node (lf 35738221912093) (lf 116562057658446) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843417) (lf 1098966279404814348) (lf 1843417) (lf 1843417)) (node (lf 8523833451) (lf 107763280150566) (lf 8523833451) (lf 8523833451))) (node (node (lf 12953329809) (lf 7600923328666862616592) (lf 12953329809) (lf 12953329809)) (node (lf 15503794375) (lf 9372081019704308629600) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 8560054940210190172174) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8707709980683172020280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403964965) (lf 1008922871206674460) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 14966882372) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 747687708834709540) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 11275624488) (lf 113810124955787) (lf 113810124955787)) (node (lf 3422855189) (lf 138549740404776) (lf 3422855189) (lf 3422855189)) (node (lf 134705007206597) (lf 8781451894593591590920) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 91270471270436) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563844233) (lf 1135030264486920288) (lf 14563844233) (lf 14563844233)) (node (lf 8523341855) (lf 7600959383852160712768) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 7231889365801174908940) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 101166478721066) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 95119098552453) (lf 9298167898639304491024) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 950363984375562252) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 114358739402766) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 7231979464182001549372) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 129755526299716) (lf 1597579)) (node (lf 57727112241189) (lf 1008898681950502940) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 122607895838776) (lf 13893214411) (lf 13893214411)) (node (lf 16443547845) (lf 8707601874500905631764) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 9371720695450234617886) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 6272532570977943535624) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 11141382182) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520417992845) (lf 16644333688) (lf 88520417992845) (lf 88520417992845)) (node (lf 136902151184553) (lf 112161729380396) (lf 136902151184553) (lf 136902151184553)) (node (lf 103367511432038938879508502) (lf 720654015100207116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 101166076067876) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478020865789331144716) (lf 86871082516496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 8389369885) (lf 7674728317161321299980) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388927) (lf 8560118010396182773810) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 15033171996) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 1044957720103157796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 7231925398996240449556) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 1335324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 909351) (lf 9298023791147809767454) (lf 909351) (lf 909351)) (node (lf 114912858284177) (lf 846764700003172360) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040911055) (lf 855785095008075832) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 12013887643) (lf 138551351017536) (lf 12013887643) (lf 12013887643)) (node (lf 6510288981) (lf 8559955859918876213260) (lf 6510288981) (lf 6510288981)) (node (lf 136904835801273) (lf 6789203551122010554406) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014166282383) (lf 9150359758868735950864) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 9371954907919625748556) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 81373390077966) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8707908135768241799218) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 10994736873683535806474) (lf 1135017065582231580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121509793800333) (lf 1062972119552196658) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108474212521) (lf 9002866873271107174420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648401546) (lf 878307491057238046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362412049) (lf 9371954882630858309662) (lf 4362412049) (lf 4362412049)) (node (lf 1745107) (lf 6936723444023752441864) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 13154648132) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546515) (lf 1144026468625399884) (lf 10671546515) (lf 10671546515)) (node (lf 8389107757) (lf 139651802185806) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 6789140486433576091660) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 127554489745446) (lf 2072827) (lf 2072827))) (node (node (lf 1008911880453079184) (lf 9371810759746200797200) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 1004393985495842824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 97866064740366) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 104465953177656) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094009381) (lf 1144037459110920220) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 1099008065611399276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 846766900637040676) (lf 16846250155) (lf 16846250155))) (node (node (lf 927820697673220230) (lf 918841537910636588) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4094107669) (lf 7600923341861002149928) (lf 4094107669) (lf 4094107669)) (node (lf 9003002018649834406084) (lf 8560117987306438590472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 7010528450110397169700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14564139169) (lf 1144050657881211000) (lf 14564139169) (lf 14564139169)) (node (lf 17114325151) (lf 9298059838636526469184) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 7231925394598193938444) (lf 2056403) (lf 2056403)) (node (lf 139104664527069) (lf 8707718980185845383210) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1026915284316102818) (lf 10603446300) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 14966423564) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 747685509006147604) (lf 7852597349) (lf 7852597349)) (node (lf 3522869) (lf 7674728343549600366652) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p37405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c8a085c2a31f13642e9504b8b7a0dfc825518d89c616228c5d03d004946262628496a30f168c26685cca30b195c8c185f8a2e70d9c8b951838d221d743c351138c2e07fa878c1a321e2444a8c0c1a321e222528bec5bd22f945fe2a284af0b8145f61bc904aa2a716a428147d79006202444b88550fae214c8a981b0a1b3137c86c47df901a1f7a8bdcebd1daa0c1473f51798b46133c2e7517786163c3a8bac71d0e3217e287dd0fb036145ce3af878aa2e3200c404889710aa1f5c42981b10ac6170a8b7c6c1092145b62dd837d0386161c3d1514ba2961f5a3b1c7630ec217e28b5c4e30ec21ba28b4c5bb0eca0dfc3d4516789be169c281516589be140a27fc3b509fd458e25c841f08cd3afe1c48ebea2c306940588130a2bf137c27f515d90aa214a8adc3d10a8a128c2d885910b863d6c42582bd112e20ac23f515987b214f28abc5a50f15441e32b9106a2ab16d407381b4a2a7143c2e151518e3616ec37d87010eb24542885c4dd221545463d0914f8d721af42fc514d8aba061a88fc355223d45262d99148a297225c42551138b66444a8a4c5c31096225c889c7d7112a444a895c5b3225544562cf9114a26716dc8995147832a03bc0e05145a082450e1c5885310aa202288bc5590cc21d2241cd11710714506425913f912e225289ec75f227716ac350878ca2730d6c87b51378292447289ac377036144561ba9114a267153c2d085d0a2631e5c44a8897225f200c1c5512d86ea16d4895c59121ee4464445850d111a21342e1510d8b6e4432894c3130715449e1ea8414a0bb41743b95125911a222a891c88f107613ba890c83f10aa22443b9481989a617521f8c3f11072223440c511f8ee64174820483b90fe20ea88ec5992237137429f84ef20ce410288cc5b30e9e43dc3cb888b222f223444c51158b661d3c87b888b111a1f6444c9113836214743cb51118eca1c6c887c5bb06f61e8a886c5552205442e277883b10fe1f3c0d151098ee6170c82ed05d1115441e38d85bb0c9a17e43b186b90f41441637d87010bf11f7642a87dc8f9b22343e651038b4a1742880c53b0e8943fe39690fd90a6215444150fb87161f5c44b8802a1f316ec38d87a2a1ef1d3c3b950f5834643ce3eb90f1912e1f2a877c15b209510a62148588a10b16dc84250ed8a9e1d120fac03b03e943ae2d383b50a0118ee05090888c7318ec31c853ca1d3434c37180230bf1084e0f5863b0425439e02280e0a1cb028406c50e38c3e13f438950b7854a42da855d0ab0fc142fe31890be81c71e0430c86ae81bf037c00580e288df18dc33e846f0429438629d8188a1bf187c38550dd81f6436e030853c8b97149429385caa1b3168428150d7814e099a85bc04501c242dc1b650d5801203ea869c1ef0dc60b9a40ac8491029434622784630b11433e1eb8414a19b1e041b650cb88be1622864c3d90049431e1d084e90761431604c810b017d430e2a6853ca0df013427e8150842701a4109474b809a41ba3a1c7430a4e1d2a432c87710c943060cd8199004942fe03182148f7b221c3de50bd80c6099c2f38214a177189c32250b990ee21ba85bc7850efa40f21e6c3a508c20f32305c3a10c1613a41d9503983d240e285ac45d08961622435c58308d51e462ed886b110a21623c4c7890ae61e42859c3a5079942c6034853ca15f07a4023829f03f942b60318210a157221c3fa4873802a05423d7c7af10e51fa644287e8a153026c21b908704bd1fae0f4804f0c46080a346c605074200d421b83b30df21a323d5c7ab0fd5217e2ed87af10bd429e1d38065091e18d41ef50a58ce619d42c450a383d218843718205001a0b9a850c6e30e15427e33b82668f771fb43dd509d874a013c31183c8a1370e94027862307951fb644287ec88df004c133446988de15c42345099884611aa84bc3d90ab6105284ac8710f8321243e050938f7e424643b8812a11f07a402786230401423643787e390ee1f8a845c7bb101e031c0a483b2a11319f413350878d161fb4442886aa10b16842a585cea107225c3eb41038c361e1a080c1010026040a840c6e30e1d27ce4f986f913f1339e0568588994b1b8c3098708993f327c67382b71949327e16082b5193d41fe31b86710d89220643e887f100d172e2db85cb0f42160c248481d910221d440e507d844a086466a507b8b6e15542e8507981b6168c0ef50598b72416283bcbf717f214f233fc67f04cd41d61a590738ed21d9c2fc50718d86072420bc1950049104620b8525082141be1d284fd0c3e0f32836c67b0cf21622835c55b031141a62ad818aa0cf2134325c88d1071192632585d70c9141962cc84ed0342418e41d887f0f9d41862c981a10b82417e3e6905d911a213282dc41b0875415e2a985b70976415c2b885cc8a2f147428b8796a0b30f5424b505787aa16dc25d8492a0ab1d943d244c78b6e131c2d185cca0a71d7c3c75051883e1192827ccdf05763412826c797106b1f7442a889e831b1a042c44183831a14a40c143459022221c41a4343868a161c1a146c382be064c0e446a98d8603fa34cc6990d5217e2825c1970385412629b8527208f024c2095045830a061c821c08d064941062d7853f0b1a170a81fc58f095a10ea81ec09f0146162281dc5f30bbe40e60258204a06f04fc173503583c207d2819c04501b5) (ReplayFast.packedGroup 6 0x106c23c523b809a0f2291cc4470b1148b62d185cca3731f943e080c8a3270f5420651158a9e44528c4c5a10ba145fe0a29166a2e300fc0218500a2df017c29e5139877e457a88fc6eb2237051428251158b421732874c43908f242f64158820a1170e8484550a98aa248e283ec607215141c62cc91b8a0cb164488f50618b5e45c23ebc5af0fad225e2de9070911b137483248878b5e4182442c55b245921fe2c6911a90fb0d6c88a487783de43a243ac30d247521b625e916e90d316e48c4485d8b5e45fa0fac60f03e9216e2cf913890ab16bc8c9480d83da42f2237c1ed08dd16d6111907c836716d40d945c78b5e171a12fc1e504bd0ebe1d083ae87630e841d843b387420eca23dc5b108f513be26e84ee89d7137427544f189ba13c22e2c5af0b891e5e2d98796836f16d40db41af8b6a06ba0dac5b503691e662d987988f2b16cc3ca479d8b661e72240c5b1090111fe2d8847e88f316c423c447d8b6211f23ffc80d0ffd1f4e42a87d28f6b21dc3da4845910e2112408c88710211f2644387c88fc3221c3f04859910e21b2412c8751049212643f887c8ff721fc3fd481f911a207a411c88d104515ae44b856a9003200443448179002205a3dbc8490f6d176e44285da883b221420e45db90b2176a423c85d0bb5211642d85da8ad721142b5481f908e15aa20ec81f0839082631481e383c608220d8c5b5036117062d785c0a4b31b8c92bc14105cd13fe2a685a709fd49560ad81c28f3716cc3cd51798b6e45e290ec55b2439494e0ee918ea1df16f487751038b76440a305c0390c1542fe0f590bea1af07b486b50ad83d642b231dc1ed0c75420631090808cff07b433f50558b764152102c1e90409080e0f48202878b0e941e243cb874a0f2a374c4e30dd1050e272814283ff07a40ff420183d208020fec1e903f908560f582148ba716dc2e945d18b6e17422e7c5b70b9d17362db85cc842307ac108420f83d6083a106c1eb0419141e26f85068a03137c280450589be1412215c3a908550f1e1d283c687930e941e444938b72124a2eac5b70ba90f7e1d383de84cf07b413344958b721252248c5b90921125e2dc8496893316e424c47a98b761ea23d0c5bb0f411e962dd87a485cf07bc173503783de40da0e3c5bd038d07062de81c0838716f40e141c58b7a07123d1c5bb0f451e9e2dd87a6a4a31d6487c516b8e3e45aa263c553098d1b0e2de86c2a49f05640c251858e8a1d0c8f48719230907262de81c8a49b0f5c29e524b87aa12fc20a5249883e11aa923c559248b19843a0484390861cb2921c7070dfe453a920c691235148fe3168668a47b16e41ea853ca4770c1c1878f10a473061c0c5814d2365451e2de9146a2470fec29e50b98df2448a40cc5b70ab22062409c68b2172204a91bc19124631be491852359122209e42a8826a24713742cf8361224520fe41f8890a30f16dc8c351238ee60524891472fa36a1cba919c0ef01e20092918c59f06c246e2917c15b2095170e2d785c2a45b135c04781850a721052915c5b7039e43ba914c7170e9e167c1b086f311161dca889c1e92225489e0a29164a44b05140c352238eba1d6c2fc481b90fe206a90fc69b243d1f5640687d4a4430d3c3c5521f8d2217e290ec15b0396023c0c2521b8b4a469a90cc73110f2225644b85b3112a1e5a8a4c5b7220541368a4850f0a1a413290bc193082d4856069802489db1374276521381720692908c6712351475e2ce91d6a26b16d489a51538a9e454a885c5992215483e3a4862f0a79482e9058740a41b1c6c3a2520b8d8e0c9c3c452098292068a3d6c2fb05ea068a003c00710921eb2844c1ed2111140e26f85a90a05481e047920589ae04da901c9b701722c7a900c145034547f626b91fca3ff0c940c1516f87aa45ba8fec55b011e04e409b809d01c20124022840f23f714e40c2483f90aa20fa3e3c80d0f8d20ae44b882aa13f07b484f51f98b4a46f62db81cf237947de38d915123eb1d048b59106a3e715a42b081a2a2a7137c8a951f189ba150c0a486f70b3213ba27fc4df09fd43ae26f90eaa3df012406c48538b5e214a880c529220147b62d586a10f0d47ae2c4878723061a8421551e98e3a19343a051e78a7a1d0433083dea3cb16ac3c351e38f12478c3a251538e06454a8f1c69b0d2245d28f0cae705a62c6a8efc4bd20b143ee2da90faa3931c5c3a783732261222e39691c9111541362d9904ca3bb46d439651318b6644c28edc74f23b30d843799108a3af02e40d051d5883e16228e9c58508d947460a68024a39f1bfc2fc50ff8a8e410437b90fe90a7464c42988551012473618b8353071546462d785910e9e46428e5c1490b321bdc88551c9911a21ea8e3c7d310aa22428e2c5b70aae440a826d04d0361467e2dd919ea38715cc2ba8346a383137437884eea37f16dc8dec5570ba146ee2a89166a373052488551b7811e41a28c7c5b7231d46d6325887aa367021403e8024a3630c5c8d7c6f70e5946b638b9118a21316bc2a38591221146ae26e83ad09d5210e89f88788a3f225c421851ea3531c7c39085f88a07154428151a78b6e134c2a985cca34b0bc473e480b901a202a8d1c89d105f21d441751a18d421344235519f8eb21e8a8cec5a522e5466e06f9199817235628cbc0b91aa94656379872ca327151c2c985c2a323)) (q (ReplayFast.packedGroup 6 0x4da62a99368a83b16949ce541b83320b9a9ced19f0eb21c7c977c78b273a1e32944c1612511133e2d184cea2db1be45b745d18e2e29121bec37d0ba2149c294916c86fb15d42b9837d25de0df43d153df8b464f7aa0cc55309aa1752397c5430e5e13baa0bc8490e61174e3518788899f133c2e953bd81da06de9de81b69cbf1be472f52938b2a0eb494954159c0e0bc46fe54138e1a3bba6e7c10d1b9d448689084eea82340a47de82f91e5d503e3f187bea81b199426b8410a8171a8c1585407a80e09ac140827f1ae9501ea038d5b050a3bf2a04c26b050609fc7bc540784de09b46b054058096500e3108204a803013485951418ac2170a204d1410b810fde20483f70a794fb6317862d0a794fae2c684eea7c7208c21f53bf8c264efa8bbd3e327d645dc7d453eb85ea0be479353e39e724f8c80953e7a7ce4fb244ac8950b814f9e9f382f527d54ffe30e82a304094fb676a93ed1d714ff6641876d190d13b61d684ec907f20fc87b53fb8de6210e3a788430f2d4fe639690fd0b814fde3729036a7eb1b8c81b53f3868e19fc1a153f18016099a9f7c3ad26f94fb61788e8aa7d70c2c73d53e7a7ce3aca9f4c4c10ba54f9e17c8e7ea7cb0a7484f53e385e23f3a9f0c2630bf14f7e26685d2a7bb0f9c76f53db9a3e044c64d53d987aa12f420a53d78b26151c9b053d58b26215482f934aa7a74ed420653d18d42414244ac89510954f3e2d586a108c94f36428847ea7971564330840ca79318c410a53c789a204ca937c6eb24dd4f169339040a787011c06c53c1814e0092406c0a710194efe3088788a77b4b7c23f53bb8ae217329dcc0a104cd4ede25b8494a76b010c85953b3875216229d8d15d208145561bb9154a75f16342e053ad8d8212429d5c62b0ec54ea629d81c8a74f18ac30985f8a74b1d8c3d053a38d0202b413353a1808e08129cfc7170e594e7630c870ea737186433885f8908f211c40a83aea7331d941a35397a1260eba97fc0e925fe11f29cac6670e914e4e074811aa72303a40d7538f902e1f9a9c6d16522be1e1c0a7938b8c360f229c4c3ad029222329bcc7a10f461ac41b7937908fd4e1e0ca80f703814e16415847aa70706440d8538187be14f29bfc0e925554a4e275929308854df62ca905b252613aa9bdc3ad1aa14de641893778fbe06ca9bac6f902920d8472d53738f96420c4159371a60e06ba9b7c4cd24c54db62f4870aa6d7187c1e253698cca134c20a53678a8248c29b2c7590b5215448b292430f4214ec9208185030e094c3685363a6964d8682f85c2a6bf220c9aed15d0b854d6e370870aa6b3057404a53578d421a6c1e453398b521c0c99c5355813a03629a9c8490e594d461ea8490a69f488c3c3534d810205740c252818f9a4494940481b8aca10fa1f5c84910360faa9a5c19103454d26040815d261d490634d9240a68f106c2b553458a4e14ec0c253438d42134436c534180920f1a99fc55d06464cc499ec53b030d4cee2c2846aa67315741919184a66f012499ac61f07954cce1e8925aa663157433183230e914cbe2c6853f09520eb4946532d8cc60c8c3a1532b8796186c235532980c60852993c0eb08f54c9629d8748a0a312dc82853238e361d22990c53f24614c7e8a585c0a63b02340c1531b8eb24c6638d87a0a62f02340c553158172367a989c5250a72062232ec65d0bf14c460a981aea61f15741918188a61b188c859530b8a76062a428c82f10a14c260ad818aa60f146c23d5305893e496a981c661082a104429b874b248d4c061d58412a5ff159c0d751898a96462297ec55309a6175297dc7cd03414be62d1907aa59f15342d486a1099243ac1da92cea5ef198c3a152f5875610ea1f8c3ad0b2a0fc427652f380920f22978c09d01b94bbe29d81c2a56712f495943ed90360fb2976c58308d94bae075811aa5d320943e852e786fe4b8a972c74f21714b8e3b287a2a5c31e8c3d0836f0d6206d423e92df905e1f6a8acc06122b14b769118588a5b71d7c2c452d98e9e1e5296bc51d0e594b56021803d08d147be04e91eea5a716942e652d18b3a1f3441181a10ace10ea967c46508d2108c966c04501b147768f886f723b94b2e2b28794a59315a43cb52c78bf24b1621286bb09214b0e33585fd0c8e1a2c42c8862a5831d3c38b8794a57f0d042c452bd81ce0ddc0da88350f2d4aee0539088a57346a43d052b78e2e1e5a95ac6b70f35489e3759226891b41b4246842aa5670f5424952b1a3d2488c3c552af8846119a956c71723214aae1e8847a908b19144228862a553010c1e352a788421622952c09d01c14a8e3ee81b4a54315542e6529f8e2e43fa94ec19703914a6e2c686f12082419e83384eaa5331df42c452978b26170c0c892959096420c0d75293904a20f2948c58d0dee49d2947c47f23461e62946c4ed0c964a2e42685c0a513057c01252878e2e4a163a78796a507065c0e05281a3e61dca93fc61f079149f620f84908e2716942e9470d8e261784386527b8aaa1752855d03521560b8293cc41b08f549de2b3847aa4eb170483384eea4e7057c0a152718c6e0852937c6850f1149b63ac87a4800f001c423526b8aa61732934c6150791499e426864b23e1499605080e087d70fac39452638b42152c2e65261809e188c10243eb8a320faa92fc7590f41497692187a0a4b7) (q (ReplayFast.packedGroup 6 0x30caa90c66b0d15547e02e8210aa3b0174106551b80ba18c410853fda7fa31c2626d51b186608c4626551b844a086461f55198af215b4a10551782120154038551595f20ddc5435513a33e1e62a07d40f017d54462db85bd03bd543e3e080beaa1b1d3c8264bf980ba18dc1084bf197e20aec5fc41e380ae078aa85c3e90c8d54260838100aa0f189c3235505820e036a83fc4fd2801311e83f82b9188d2bfe33e8afeaa0706442c981a0a75f14fc9d74aff8c6e1b1257ecb0315fe127c57e55018c6e42b2a7fc55d0e9153f617f83031e49397e0a48e5ea9f700d41d79093018153e60169034a9ef1824a7a908da11a1a2aa28c6270c065144a7ac033206953ce200909c8bb3175c2ec868aa91b205c3dc51798aae07648bc4f9d8d6e1e6278ac3d1094611ea784c53b24e21e8270ece1d1c9a3c5417b8f9c9c8300f408e948c9c3b387472083031e11387617582ed1c3953c67078e8d06063b1aa77c54f0b521c0c8af54ed8d7e0f6c24854eb8b4e107c25b869d077e119296ec5ab25b953a6203861500860f2a9c9c4a12725539e277906323ad4a4e2a09292a9cb184430c8740a9bb151425185c0814b04f40528024a99f15142e354cb898a1b4aa40c06329014e76285851b0b82452c0d8519f913a227c417915d08f2142c2e04cd58aa202140a78184920b010c30a840707911a9e14a804701c10b8e14b94a6858f467c38f925106ce0b1c3c494dd0d4e178c3ac878d0b521c3a163ccd50b56537435383a5002217c4011801f0bc600641718367233e1c7c29b85270eb21e9492886a30d8e533c364948104ce0384100840d280e23f417382c7120a19045734cd5a9ba1a9c8cf83a506ce149c92894cb2739089ea728f171dea089c66a54e5a9ca086c1198ce0a9cb33fc10e8f4aa9c716a42d590b2a9c3003c00e85ab01c153760f6836703de0d0aa26c61b0c3e1e22a1bc4a9289948461188efd844a08f466646a78eb20d9c77e85df0f4a467c38f872124225374353878b0f121a64a1b541da83a3c9c1408d98a83b09fc1428d688d4f1d641b386a7072a0e648cf85370a4e1e9492886190c3e5074a5f817b08265362a6fc0a121ab435406d543786ce467c38f8759286d53769df914ea9b7003406d52118b524842a6cc6c11f57136c36c46a78b561a9c3c642c79ed23d041638faaa9af331474c821d1d0d336ea6b8237043e336aa6bcf41043a33caa35ce7b1d22087c75b4efd86ce467c3ac87a528d646a213cc2791dfa35d413b8d609dfb09f477e42799b2a3c8c13a8f7884e709cc13c828b1e0109ce6bc82731ac951ae338867d28d61e32a6ac1510311534e00f801101c1534630e8200a99300dc01d80331a7949d629f927485c70b8c1b391c32991533e1b3831d0729480e9018a26a99b07340e154c986ce467c2939251273a53240f69211074a532e2808367073205c41ca54c985c60d9c1a154c783b64522a62c62103fd1ffe37b87fea98702f405b89c49dfb0a3c77e54c1808e07f2a5fc1d7073148461b3919f0a4e1d643d29251273a1e340819210a63f4c7c0d754bd85f6389aa5dd03d2599040e2d487070206457aa5cd05f03491ffe8f8814910821ffc1884f339ace0a2479954b785f239d2a5acd6905123cd2a59c2eb1d1952c61758f02a95f3e04135827104de3cac80b93ff1b3952b6044808100493be677c827104d63c2aa55c01b02a13be67b582831df152a681e945b01b138ee71d94a91e1a0c1c70954a9860a0c0c7224e3b9f4638ec1878f04a397150c8e5472f8dee1cbaa53c61d03fd52960228150a947167405e81a6a65318dc99441a9a81e40d20cfc19f0ac606a2316c62d0e4552862a385c2a93f16a434d87070f0d527623e949b8abe1702a4cc7a50f4e1c843b154978cca4f62a4ac58f0b8103de07c80f70049524e06f8d58a9230124a46548f821a3742a46c09d01b5522e05080daa9131b6424486d0a90f07ac0f48258a90b012c28354838096013c2805481842a1c8431b87a8a8ff1b0426286d6a8fb0ed4a06525da486497436a547b8f1a49743c5547989921a8436c53e3a7c62132a3bc363034951d62a693d8a8e707bc0f68342a5f71f6405c859d25f551c6371946f8c321c2aa36c70b0c3e1402a35c5730aea0d22a34c4d70cca1052a33d22326b5519600480daa8c718e410a41618d8605840e488970b0a0f7424941618a7205842499461884e0092875c54d21d519d633a842aa8bf153420a545d84ce19f433b86d4a8b701140248500882f50fc20b525d8eb2490492e4417a4660716a1f81c7038a058420b407f810e01fc01253ff808e4ffaa2cc09d01fd515e25e86c10dad51569308258a21f1d948875453812204daa28c647289f20043f3544d875a163482d928b90464a2aa25c1970389512629485390825511e232858323d951161ee80f309253bfe1418efea8871bdc77754418bde1c3aa06c09128195056a20941505ee0bcc73f54419c063acc1848e7aa87f064c0af81c2a87b4e3c1d7543b89ae04e2939c19324e550e60af917ca86f15d48e1834905ce006c13354358b5650ce356878ca4df14fc2cc84ad01721704443884d0ace208c325843f24de13baa18c64700ea50be3db8866a85b064c2c4542b814250a601e80daa84f127ca12c41b08f9508e00690d2a3bb150c8ee54218d461e32a0fc1491cb5) (ReplayFast.packedGroup 6 0x594e3ac94208d331e343c586ff0d3159460488414ac9f20bc41e56018d825802b26c5e50bee1c2ab25c139091204c2b24c0472c054db62ee936cac8f3f641848f1cac8b178c2fa870aac8708541ed86370931590631b825aac7f17ac2fa87232b9158f612a90bf04b958ee04e963980b203eaa1dc08f287558de6258c1705ee318ab1ac31d07394c36027930cac671b243d05631a89a0f12b17c04b040558b6025960cac57027407d56298dbe1c2c2ee8722ac4f083410780670c7158962a590d924fe531a861c3d92185588e13f8f34888707a40f682a6887b10f42af8442a4d30ffc93451c18a864702b10c61d0405523ea478ccaac3f177c2f7870aac3b03a423d558b8e9e562ab0dc5df0bde1c22b0cc2572bca0972ac5d58b250d585e2918588ac2b1b8caf34bb38a8615245d956138836127c35b919f0f35584635b80eb2849583e3759274a92b127ca4a560d8c3a0812b05c0f3026d582605080dcac0f03ec02c93d8ac0b1a241af8770a7f70ddc9fd56038c42080a217c42f11314fee38b93faac03131424a55ff8c321c2295cc6c1257157f67bd827f1e0557ee1c88ed6abf31d643c655f78b720f5486154579fea0e4c77752b990da515c2c184250cb24ae2afac37b20a957ce2a3858f0dee419aaf8c6950bf15366a6c86d0abdf40247c5827b204957b61368eaeabd7177410a55e98d1202ec21f540186f60e52399c61b280110be892864b0b36150c37884eb085e1cca833c4a9075a419c2e055e78c421c2a3b7c5bb0eca339c1a4442f885e1dbaaf2c05d042951062ef9440abc71bdc27755e18ad206caaefc355071643ec40285692bbb4494aedc3550de61dcaaecc009001603eaaebc5530976449aaead2df08f5574e1ba90fb0ad244c240dc7750ac2206aae8d083227e06cc2b492b6ab9f194432d8762ab9b1c5c5a055cb8de61bdc5cd55c9874e138429e55c3ab86127c52c55c78b76137c2d487592079571606580d10049493e2a8814d249d570e24e84a914dd570612783ff00a156fe7f28ff1086e363aadec5270a764112addc5210a5e0612adcc5df0bce19a20a1c15902854cf6293933cab6f057403555b5a94e07fc3108786a3f714948fd558f87b201aaabdc08f2b1e55eaad9c415081e185485951af80b200f404a48cf8ab606140c38093064923362a191ae8e6713742ca881e80f72334467802480f3230445f8024800301e4000807a8e571cac2868732ab631c5c2cd86f306aa4462ad7d1a3284956b646c88db004956ae47788f1004956a60ae80830309569e38b83752231569638f82e6ab23273c94389d0a8a7135ca2955758986173c2928529092616140e044ed8b2a13b2a7bc28f29ed484e2ce9212a523151c94843f18a820fc2832c6f920c953f618f9574a4eb163493a534b860e53f294dc53f253510762c9934a87470e8c20e487d832221f2aa4c5bb2b211dde30f8776a99b056ca664f0980ce3c22353c0a10d4d48362aa920c90db16ec43641f583c207d2946c53f0b1a4a328bec15b22f9531e2a5954886fb155ca6341d583aa0df2ad1c5a5254156862a19598a6c705249b1559f8e9e0dd48265461892e12541ee9460ab3b076c8c4517d839a45f2acdc7210e3e1d8c8a787a4a187137c861447989460f4423c448d8b1202a4246488b8e2e222c87b405f80be0fd41ef50e9883643a2accd2310ad242e2acbc1970b7a1d7c2d58588ab2b072c0ad818b228e46ca9b1c58d0a7e4d8aac9c41b1e29564627083a70aba1c6c29e4ebf870a3afaac7c5eb0bc655f4334558d8dee1bcc4b551218df24482ac5c899224a1dbaac4c54b0b42457aac3c0bd116556161d285f50bc61544385915eab07059429e55819c76394c1758e20aaff161c3c6557d89ae55822dad2110b6a3bd41178ce099b70bc466d557b874a0e9c2ad8412aaf31e5cabbc51d036155d6331825aaae70dac1ce55718022007c06c80e12adf13449e7556d83e209e4146827286770cec2c4556b84d60a0c7b955698faa069aab3c75f0f19411e2ad83a5074e19948235565896e4f3aab1c3a5028a25562a885009293255424f84a9129125564aa84a3128d4f3e1d283a9279d4f8e2c7849f08364f8c9d75561874a0e9c047855b081d557e262955aaabb0e941d485ab0d4211b26b9cd8b04e235caaadc3a9074e4eb29e5c3a5074e4f2aa5cc58d29724ebaaacc4d101b1555e2a78500aaab05241a98e06aaa7056c29e55519c060be46fe554f925e0eb449a554d92be254c1d6896eaa9712f48c955498b421402aa3c0b701722a623bbc4fd0795197632a865c8ee31dc42b08776a207155c88155458b26550e0c8950ca29717148a581b2a56b1f7c45092b4aa8354ac5ee43cd8092186c1e6553f93b22e14a9ec4ab16f554ee004800b020954e607380eb15ad54de0f781ed06954f9605093e4aa6b1a0c2fc55338af615e42dd85bd07020d1aa98c2cf15cd54be00780e0a9a3011ca6850778c2e30f6023820097c730f429885330a6a148c5f19076aa5b0a24634552b8c62083a5facc3917ea09fc5f64c3985020a1461c552997fe09bc62a54378a9250daa93c61704a2546e020820098e7092ca8d4c3f8f6e1f925f1c28f18e52f765ee8be3045e30fa5eec23117b95496205809497bb08f45ee55238c6e083a619c06304192f7e5ef821904462f725efcbdf045e)))) (q (q (ReplayFast.packedGroup 6 0x3c269028f09231e28fa784d2050ebe4d7c0a385491e125c5c52287172dca0e2c87f8351069e28f451385a90d461e3c37596df8e5a21e643c96df110558c631183ca9e131d7c046854907c2041c66583712e2a18fc1f383e926863b7ca67909d10ae09644058f0907160d3cb18944d19aa0f22b8acec7042e3ba4b8a824f04923a3474f802d04fe015c03887b10f661fa43f090350baf175c0f1571587165c5490c56d989ca16229afd35f240a463cb6c8af2a6bf4d4c9af54178a0249fc8b2535fadb2284a982c3d1299e212c4159304a4330e2c87d9417100d1cc638b92190e6215849af52198e2e4862b92c04b03f95b6618d87252e3d051e0a38b43a31e48120a3c1471686597c0d596d8ae43332c746821d1d3d2d0e5a1808f240a06acb929159a2b25c82b92c725062e5c7ab91c131027212fc0825691a2162d820a3cb432d22051c2a3808f2e2e2914b72831707160d4451396c31472163c2e1884b2ba20394903571786ea2912b72c5472e2d5a465a196e5028f21544259083109a1f340c8808f028e0514a8180b106e25a440d941478322156c0a38184adcb0c5c7638b432dca023c39283252e43135ca06866502720f3436c56e5968648140d596e480a3156c0a78050adcb1c948ac96e52e3f0c94763515989ae137c2dd855b011e514cb2894972de24564ae3810496872d0c5a25201a4024592b8bc80310125b7e89f915d2dbd2d0e5a18a3716960dd442955bd862e4a7a5a1d5bd146e442c5a155bda40a1d7cade81452e2e28daaded2050aa216a439291652b7a14043d083a51216490ab8ec287087d5c6e098813901ca126c23d5719900a1f348f9571786a64f52b8ac8090ac64d72b89c6a109a21b528c7c5a5231d3b2675f8ec8ae23513485956c389965b0a8b0c38522c15c3e3ac91ecae1b0d5cb6d570b828a02c4a8152058dea481459f57098d4a0ac2b83c5b9083e53aca7690730b125c16a2290c0ae070ddc0d95205ad46481437a87250e1a572c777570181e65712b7fd24f00495bee30d861922bd4816b7d86f52e020c4c59d81910dea151cb5a884b109a213c84187cd109248142a8808d263a062c0a281532dfe540ab80d6fb0dea2cec37a85472d6a212c426884f21061f344249205011a167c0c883610de6069496b96ff81625a440d7520583221c9419296ff011e46dc9889204adff1bcc57496c716654c460729310adfb20c43ef81aeadf3167cb7c56518a6e149c3329650adf71bd451a56f986c61a24b6d91c70ee95bde1bb8b80adeb127c0769424ade71bac28252f588364bd2b78c08d02715b1e18c96c690734a1c41c91c0addf196c12d56ed8b2e4482b75c685051235cab74c3c108cd436e03290daadcf016401256e58636284ab71c4d7081d5b86268813893eb27d44f283ad13d95b7e8a092b6a6574cac23356dd84ba09540ae93c8adb7167405e81a4adb30e0476c414782a6051ab6bc07d2b8a04d2b6ac4d108d159aeb35838aada70efc2835675acea2132b51c5572d455b462d184cd0b9d5b3e0808dd0ad9b018c07d564f875a593c99943bda8b6036a028c3bd22e2516ca418050ad97172c36084c10ae215cc24885370f41206e3e887d5104a224c40d5333893a4cca974c41b25d210ea8e0c59723815b2615587eb08d11eb63d68ebaad8f190439556c58a561622b61c0d5027112d625a85ce89ab135484256c18fd60aaab5fc24d215d5af6860858887db0fb442746f5ad5a1bd2b5dc09d02712206440838aad731c342c1857326b60efc30c8464ad6f15942af95daad6b16442e156b38b224fe62a393f8ad63212439556af8dee2d92b56c3712bbf0d5437983170716201c42492d72bbe158c87d52d78a1e4b5ab35d66b21f5505e28e9416a1bf140486f9164ab2703b4ac956ab86e206ca21cc59b0eea159421c56a9a38e0692b37c3ab2cdd5a9e26b86d8ad4b332cb4fc22f1d1959fe0d281a30172051482289caa6e703a420d937303494c061e79300acd7201c287967e8deb1bd4521935386e2214a37ad69f23122daa376c1450309051e1b881b0816b16740c88353062e1c5c1ba93532cd6473489886ed0dea05540ab8803100a201c3ab913f0f9a21243cd81a3034a1cc4313814701695a8e26c85d4816b02d4003510b8a861bdc88556a187561042b4fd69f16ca1c94a21c70d2885442e0c8814906a6442ab4fc7250e1a1bcc777569d864a46da93cc49f24f15a6618c8afaac9f593cb4c569b875a5a62b3dc41b2cf55a662a1859509d5430e0ae90c2ad2f024ca4b5695852a5822b49c61b07895a460728130ad1f03b423d568d87aa12fcad9535386ea1c5cae9838b0a1e4d4c403568b9f5a398417b8f2aad131bcc37b8bd0ad0f13049315671a13a59c41e456858d0210aab41c4a120b55a068398588acff212496b567d8de2562ab3dc4a108f559a6b348440a6ff12ac20d937ea1b3152c86c56798a32496ab3bc55307aa12ec20750c9874e4322b3ad1250ee159ce2fc826320e959c630d82a8acdf0514a63566d8a96516cb124699a4461a62b35c7172ba54f4e25d83d50aa64f4caeb55dd8f7a1eca43dd5dd10f5172e36084c127d2172c2e6566987561bacac45667875610e2b32c6650da5598e2619084acc309ac793565f86ea2db2b2ec6f10ee5596e39087a8acb30ddc9435657a06e0d2ab2ac4bf20b1) (q (ReplayFast.packedGroup 6 0x5b4ea0196d304095cee3b387690cba41cc38e8746ae731d3c3ba4d29822634a2951c37725455cde27284e305cd4a8e3a78f9d2546227c287915d2d694a8e7ce889f01da4a8ab9ac6b70e9e1e62b99c85108f55cc63308410ae5f0ddc7ce527d8ed21aec93e572d8032007c1d380fb09255b1632b8742a4ef20ac84180e9036a06cc28d9276a4fb16e420f84b72d8a49f2a4dc547293559e624f9678accf1a14b3348798a8e21e2b8fc6330e455c2e32c970aae37011cb4a570b8c9e17e2b6cc15d03114ece27093b2ad8f1b049b256af8d4a11aab4ec16f04b55a664e98b77894e2ddab40c4af0946275aaf1c59121ed5736041906aaa07107c24a549d8d5a1e3aa4dc58d2bc5521e37996aea8a7163427553b7862e46529d6c41f096e11aa9b8c2dd05be2b9a9b2c41f276d2d0e26f85b9083e12dca768b42a3ab16e48ea5361894e03a49abc82b210615a42b2937087830f0428052ff8b72107c25b94ed20a21a74349893693e303b44f852dda0121db481252059022218a8ffc0e925fe146c23f51b5883e12cc9a851a18fb6420c417884b293611ea8c6c5b929da24da84bc7a10f461ac41b787ff0366158c2b385c110a211f270ec4a70b1e170442590831056230a5a1d4eb2d0124de2fc9073231923e62b185c09187106c07493708fff1f6c841882f109652723bbc41f096e4eb21f7c665211d0efe26293ac876f04b436c4147a40a051c5a191790b560edc3bb806d011a0efc49c89371606190418c87ff07de05940ba8a4f118642a4211881c87df45e458183190c82293c1f788c3972e221637b91f1236a1caa1f7d179160619042d5855122ce140437583ab07de0f445c7841f10391ffe046917916060c643208937127201b406a80cd025604745278b1b23660d740f987ff172e15440a691670a021bac1d5844d07de0f3c1e88884877f1ddc0469097077e02141db83e1240a2d0c2d5814709a21a8440e84690b0653a43f583cb0c3e1e3c1b48b1b1186190458093c51429230e2a48a3523fe3a1c1478ee4877f1ddc04683b70a9248145a185ab028e1c9419288c311f205941df48f9828e2d0c90285ab076e15243bb808d0e4a0c944618551010a061c8b3850102b2580c86983a509a2207420f842311f1230e70e814502ca230a70ec085011a03540fe811d025603342a8818722ce140429c815921a60e94226849311f346cc49885ed894638721dfc3e10e4a1344350881d279e11a420f842321520efc2f688f9126219a4320831909463f9a461c0b1019a0ee446288c3215120762d591a087db128c1f694dc87df1524395881d07dd425e3bb808d076e15245a181470162035484b91ff16351dde5a1814722f22cec1db85491686051c26887772de202c406a8b1b2e5a47fe0c885930b8647ae42687cd06ba06923bbd205168613449e786a1076e0f842d581470e4a0c940c1814523fe11a4235804d0eee15f42bb85830b0a107c21191eaa3ff152405883b91469425e9028b4309a24f3c1db85ab028e035406680d31186285458d81fd03e61d7c84b8a4b0b72107ca22802521825b6284bc4a31d0922162498b8e8773164c9b09502876f425c5a192050e4a13449e7971f011e156c8ff940d28a61994a3496f1290e0ee41db844d110a14ac29883d707b2029496e51ff8ab6023c19291ff236e14e40ac840f0772054284bc55116861c94268971f011e0ed4207853928fa5a725a1cb43212e4d5a8c5c52f02ba462a9abc147167545661ae94a2a26b0d3c1b494a31635425e0a38b35226a16fc84b81472be62ce289ac147166a48142d485bf212e0f842a381470952163c2e0884b109a213c84187cd109245649b28a35240a051c3af81912b9a02342a8854726ae1bac3968b410626062c0a99134a6af16a48af9165009a4d5c0a296990f1d4d9690281470b7e425c2a3858f0952170451a85a922b2023442687cd109620ac77184c5166e242448383d108364d94b85971aa2b3213c424884d0f9a15441f091590dd6457c8b287eb009a05141e485e1206e28d420e834f27cd4566b638ae8a12f051c59d91592e3e1c940d5972f0ab6023c26b973128a61994a4b96f1013a425c08257318ab60c948ff818b0a7256cead9804d081d5cbe0a38b35028e5734047924f0ab6151c902858f146a170c3af884d109e1f34424972f0dd6434c3968ebb05da0ba420e572f8b5245943c581452d31584e2c79612ae3f051c5995699869e10728acc1470e4a4564046808f2d325c7ab96c147146945660a3920503565cb48ac8b32ae5b051c3928ae9064a0c6476352438eb2527c921916ba2d6453a985c52726155cae3ac913aad2302c40cf559ba07a03829eac759293e4c429afc6eb273d141e8b285070a9a4272988d59b0f45458630d90b29e133a3410c8e9e8ddb15449a68501078200920a3cf0906a63c249af9205028e463c0468191062e458487d838b02a61474404915d10aa5a445b685510dda5c628b0c19106ea597c2c9885527aa442c425884d028a2d9c84187cd0aa206149889160ae3344c4b8c838aacff04fc881c04b02a1051e9029103062e0dc47848191028e15249028725243243ec1c5863f02a6201440493430f9a457442a9691169e15442ce967eae530eb44ac438987123b1ab93d5c502615c5e0268776ae2b5b941c54f09862e3c221c4c3891dad) (ReplayFast.packedGroup 6 0x3e92abdce5505d6391aab4ce0f05ee3aeaa1dd43b2ad2388c1798f0eaad30c241788e46a8773c9c72e82f71f51507e68683e720094e161eb8412a5d3184c39a870aa327109424c5053802a006c07f4b198016414a584d569108106860d081d7011e2c2418e90690306056458c80d102a12c6658481d7011e068418e906902ba05648c981832e46002c0a84b099612075cabd8b1902b20574ae2943aa52b1be4a0f520783224a542e24b1996320024068800b03ae023c8be9722a0a7029cba34b1983ae023cb61855b03425a340c28151002a006ca1c8105240d2c260d081d7011e5b0c2ad85e5001e00848598b0902a20612584c08f0ab614e4b7141a183ae06841b285f703da07a42f281ef05521a8c38593e689ab07a40f5831d04a906860eb81a12af60c74bd344bf987e07d20d0c1d7011e493cb6197ad01a2032cae290c92b3e06841b585a92f4a1d2c1dcc6a320a5068604781d7249e5eb4ae284bf02ba46dc189959f028a02c426a96c316122c641dc92e9147e075c04796c32f5a02c492795c52b3e05140ae91b706262c2458c80d10196432425f83b925d2075c26a808f2d862d3c0c8808f03ae12fcacf8145016213542ce81a10fa22094047855b16b2416c1d596e2a5d3151c9748191110d4ba651c858f0a8e290c51d80ed08361bcc2e096b3109614649c243b996322c2404781d7249e5eb4ae284bf0ab6567c06880cb219205748db8313028a02c426a96c3093610549748547077228ec24f8a38a5d32dac31f8a3f0322167c1b086f3034e5ac43e74b199612023c0eb924f2f5a571425f855b01a2032c864815d236e0c7426a84df2d8656dc58c8aab154e127c5524b19811e05748db83130ab6135c20a863f15562abc2a385910b82213c42486f30e5512fe25f960a9613156c04781d7249e5eb4ae280d1019643240ae91b7063a5eacb618b0896231f3442685c49613075c0ae91b7063a567c0a280b109be023c2ad95b7155a2c44a9180632c4e083cb2a856d0b6e18c49b6915f17ba0eac5844b1182ba567c0a280b1011e156cac7812101e6103c84283ab16122d445b48b5b093e3a141178cc296132c645848b1114422c4c2cd849f06c24ba420e55b78b7a03c4b1395b6aa835504b1357ad83ae50eabd5c7eb0406185c209531f8322151c2c9931eaf53075cbd352978a8e4a5a8a5c19122955e9e1b2839caf4b023c2ad96e2aa630b4ca9857a386fe065c97190550a764aec0e4548d8c020f9c000948d075d5e86b1082ad03f902960c5818700b200fc052579f80825e7630b8202af374c74046903904a9527e27284df02a14a663c29298a39f16a4a4f91cf0f0d5e6602a8029021201d2bcbc4a72ea55e568f8814910825e4e3ea819e9e47002c07f4d619e4635829d4c48d27515e462558d129f475e447868fa705fa3e8abc8d7911e4a0bac7ec579185d20bc478e578fae6e31822e3c5470b8d11f6415913f08f951b62a885a728da459ab62c71d0e3217e488296c4af1b1b0498d5679a27e20ac35b96790f295e2e248849507ba03eabc4c55d0e89532638895570e15386e11894f49ac702640614d33a992386c69980391ac5386e01880351c355e1e78b82251de15e1670a82fb1e393c8e141827f050236526b0cf23050e3582791cd65050a3c8abc1c6392701464e0ad81cd20d112ce2599192af03163c25685c4aeff16c42c79346aefb16a43ac8786aef739d47fa83031e715de626f84e30e215dde0e7815b250511de2888477103d11f623f847d0a324b2aabac0f52aea074c2b88575092614e40e057558c2219a28d1c79b23461202b7ec4a723fe212cbaa96fc8f3b06d40d9851b0a3a159c2b4848123461e72bbac4a72ea21ffcbb9c84b11f15dc63b287a0aedf1cec309936d0cd1422e303843721155db61f383aeaed70a5cb06576980c201940bc853caecf0c7c1ce4e499c92394c1858e14aecb05241ae8d3aaec70c84a7f57618b521c0c8b9575f89b249eabaec71b266144662869118aeb719dc86b57598b26170a8cbc0df232d145e1ba8516ae1f4544b874517a27e420c28b57578992198435086ce91f306d40d9850f11f147fe415908323fd1ffe3ed87ff105e142c23f56fd8b8a171c2af96fcaea716442e252df894e49dc42592dea2731c142a79138aaeb074caba565186ce44f29f5c53f27d5514e29f9452ab53135cb284bb38a8e2eca276c54109d946be08e91aeab3f156cad451e7a3d2479aa73c59929cd52a626f94a8a71b16a49c6508b806a422a9c4c5912b3d4c0e2ac930287d715241f5507d8a824e220f2c1e520f95d362c8885cabc3151425780e92ea54bfe38184fea4fb1b8c388518d909645561bb91548f1f107c3af95370d4212dc93e92ff0f1e187c8c65155a10657848aa561d86ea2d9a96fc0e9094e5d342e385630abe142c0d992df2c395b3605396ccadfb143cb7e55e181ce5782baac5630b895bf607496fd08f95d4e1e891a0aea3129c93b4517836606d42b48516ae9f12bca67574d894e171493b884aae971a94264846aa12f03b484b5749a10644fc3cc879b0ad255da8a0c6210e2141861ba88031012418489f915d2282145aba3c2ad2c420a9a8aad13f21060ddc28b91549ac30a246b057458e3a1d22890c5910a7e4482ba1c84b0b8950ce3af9432ae83185c81c573f8ca61d22b9ec6190e21))) (q (ReplayFast.packedGroup 6 0x627c65c8e01312e3a9484e963108be5b4ac4bc02b042e09a4c4a8e790d0a61ccc3880473142205c3dc989707ce3aa4c51c61727413a3e10b8241049e3a3c754862907ce191ac50c02b04d2625473c868530e661c402394031d5a181486383e71d52185c102589fb12a39e43428269008261ccc38989d04863a3c15e8dc5023a4d52c4ec269313701040fe589980260362c4bc0770002015408393551b89625613b8eaeb12709a431093a1312361ccc38588f902e1ee403b588d80864e2ac45c5370e8162263a0871905cd621e2f78710b10b1e04b0f86ae93d727ac05b80bb14cd620e2a8915eb1031c9c75149eb93d602f44ca4d49b10235241358d46b1030a041378e78b0ff61dcc3ecd5904de3abac3dd2050c9161e62f786ae89e740e4a018711299213cca41587784d2037ac3ac243030561ce144826f1d5561c66aa82711a9161be04692cab0db07640a3586ba11e14121ddc3d52a9657dc96283bb22e961a60e79188b0cf0dd4ba458658c1e0ec49c7d38f03e9618e03180feacd359a42765485809e5212c30c36b2841617e0ef815b25396176944853ca5971574965443d81761a2421e585b87a2129423f528f8d6e4a3aaf4c41b2bd1616635b92c9a5924eba965c323031547d620c8f14912b1c6c8fa455f8a8e128c2af8f15105620bc425889d0b82158495b455f8a8e1c5c2b2855f112911e638b84789087150c3788717108511e6a6e86b7109620ac89f92cb08f1615e2d484df22a61c0ca778787009a42d49c55669906e20ac99952358e364b8a3bad2350ee91f463e887d5104a224c3ba87710aca59a295fc1970b110cfe19f92be8f8b02e4aea87c52725615600980dab0a7199cc1158518b3a02e4b41584f8e9e59e2c26c5a90b11612e0c89388b0930dbc9155837a38e216a87ac59f06a60dd40c897fb10fa60dc085830721ea06ca9a7c5570b4a173438194ef22a6053cc0b97890e861c74934861508a64d3ac23c50f0b8561168419382b0871adc776584183b24432c1fc19702b6072c0e1583d82b6072c941583b8b561ab4bdd583983b25eb2c1bc19106ea0d6c0d287cb210644fc9c1851d250960d61f083ad0956354c9a08eda9187128446143f18e865e2431f83f0ad535aa487b53ef8a921bc49f7583381ce5c0a9b9c191017212849b95831abaa1f2aa3bc0b728ed60be29f9070a5af054c96b8313030d60b61b99612b05719ec21558298c2a1d02a89c58f093e544ac13c159229960961a99362b047156420a582188aa5242c0fc6212c5d5db6300976cb03b065c3b2837f06913e0e38b879a99d73e0c1f38ceaacb7083ca91965ab037169c1da8464b0335f1c3675817a31205c486c5069812641a2c0ad407054e2c6a1f8d33d2616051403683f0b0270dbc9715811813e036ac07c2eb1f9160360f781ed06995ffe0ad81c0ab1b5634bff580b862e2732c04c0a901fd601ec038ae10df22b62c03c6f30dee2b6a039c8170f7201cac02d093018d45be0ae916e93e727ccc01c6f713916006ae58ba50df22e62bffc9690df225eabfec3f90129462e0ac918a919b1c5c46657fb86ea06443a7835b22625fe628e90faac8f02e46984195832a0702724d0130e4e402a43ace4910ea591abfbc30b1e093e6617a8fa29e0f3e6417783051e0d3e6678882f91f310b1e1bd82c6afeb1aec9a841b787a2129407481b6afe701f4047816d270148262cc9208afe3072c91757ef8aba1c6c0ad85bd039e46fc2b785730aea14f498c90a703815fb60e797aca72b15741919394afd71b2cbe357e982fe05ac29e57e78c120a3ca7a57cb8b4a5f2abf2c82b227e496c28c8794afc70d74b6d57e18de63fd225ac5a309695f7e3888746afbb1c6481b53bd87a24ef2bedc36f256d544e35b841b2a255f661bf9250a55b151c956535d8a1a4d72bebc6eb10b5207e07681df1ba114463ec87db103e20bc2888480afab0dd4aef57cbaf96568abe9c1cf245d5f4695385f8af9f01a410857cd8e364b9abe5c7590e3658cc8a88786af931c6cbb857c7a20e1d8498c52c988fa212a830c80320c21f5c89f850d25915f160ae808320d15f0e8078f272f8309dc7bd57bf8b4a5ef635197bb8ebe0da43c6568f8f9620acb4757b98d3a17e21f6c54507a20fb28b8d171282d3b2606780d70049211e1d088469d7f3b2475f83871d795ede38d87a6af6b18c4856553589c2138c2be857f2a695ecebd98e071daa0c1c75e57b3af6638141808e0caf670bfc1868ec4af6310c41f283aeaf5f0ffc1e257ad8aae1752bd3c2f705f63a2abd2c09b2e8f19b412f57238d4a11a2a9ec2130422019c29e4407880e5aca7d3d28307013c3616282bf1b852766a9e89d89c8b2dec2528b8e9c7b004c00580949c270a5ca93427b9c2609ec71e830b05e23912709ce131e1a3c9417d8f069e1b0bcc1868f0c9c27384c70b82f51c4138f613d8e3d05f2396a13dc30f06120bdc7d342799ba2042c6ac427384f209cc148827b1ab512fe01784bf00e95b8e0e99418ad871b048d493a4ad67185433456b183b246fab46c55b21920094041840eacab0164a2c419383260702b05c1db237d575641590830322230aabac4c32ae94e76076837103664e74aea55b782ba072c07881c0a55f023c2ad85a7076a43ac2658051081e053486480cd255d4d660c39359030555eeabd830305ee) (q (ReplayFast.packedGroup 6 0x15740ad95c90e2a10b41cf83a50022008c00f801900f2246448485a72fae457a1cfc74f094e16fcc7f85c5109644fc3ca86b50d662134892839f0022008c00f801900f2228c484973910b60b74302868b0dde1e42c90c4c92795610e076970291fb23f4ab7892491fb610c47e8915254624a2c21d843323f0044011801f003256b247ec5eb0eca4c64268956f074a5c8cc80984300321ac491a836f042a16fcc7f9111122a55240a9992111fa647ac90c941059e2ca247ec8fd22b6231a47ed3832106212ca6e892d059e23f2c8fd15b11c564760eb83210735610e48a85f10bd6072cbe686c5308624a2b9cc35b2e71646e26c9262af6f164c0c884a701d21ffc8ff97b6b2330b9c1a659178de2076c77759158de2259ac89c49f1195644635186d0b21f25bc3788980b21b106c4ac51b78396056c8db5729ae52259a267c0e91bf5074e0e984ceb2173dec138900eae47134406a9722ab0b169cac25327893a106c1e89326af0b1324352981aa657531ca0295889b3f0e94931954f1b3d131e1d280110752007c2d19187098e13342a5932b08ca1a9406c51a181fe0722833c53f20cd389671682b31c493c761e884a3234138ee78e8e3b05de0be4bc2556d90965252964c4a3259109ceab68272afef3e8cc8597f71e0d642e7d183011e0d56ae1818eb091d70e940088023003e006447594ef2b5563fec8588d10b3e1664c7f4951874a252ca778950b2171644c85555daae25572c2bc1cb30ad642e2c9858d31f964260ad9548b20f0044011801f003201e2c82c4d32795640e2aa9186b203135c9e553dda7ba3ba2c7fc3a512ee53bc4b358fd874a0044011801f003201eca7788d4b1f71694c7cc75f27654f3e26693cea76716f40cb93b2ab031684ac24f1d9c76560417682f71e3963de2db85552b915e7e128979eb1eb150437c9070aa870ddcaa15561893655844a452fb83224bec9c158f38afe15e429e58f18ada15bc9f6557f8aea55fac77c5330a5a1a0419a8588b1db16a48af58eb825a037ac74c0bd016e27baaf8c69f2be1639e2aa8740b1cb4014733819d1b4d638e310927cb1c30e541ce812331bf06fcb1c58dd849a580ac6dc45501b563660858deab1af042c64658d5ac061d02a32c09d28ca5162791c15100123c8ac69c0591c7a03fa958d2b131a30e94a7758cfad6a143494258cd8cc61b42958c54f2561632e2a49228b193334c1118ef29fdb0ae47f653c984aa4f2412e585782b661ba9d8c5ab23a94dde33186d896434ec444f489d913a20bc9994b1f8ebe615a58ec38523f22ca21c2cb2906fa2a5c59498c90aae2c6c2d28a270322486c8c38b1d0b9a2c7c260859d164203a49bf937310620e149bb58c9b19207644db58c9a38a2ca29bdcf7d26f5631638b83173189631e2d296b0b18b0d4cb8c58c38b0a1192909d2132f01417e05c978120be067ab68c5a30aae13342e6519b858a5d2287dc19106a643ea3e2c4a10f8926e697e89b8965b0c5c46649b98aae5eb426c89b914525b448cd8b2c8bab13042ea583183a65d7a9dac1913062475a954c555234e134c33091170b421d0c29b93b49efb625495481829bdf168cb054dd79bae0adc1608f7c9baf37bc15a8dd68987130cc1c58c1a906500ac5fc1eb03d2095a9dac40d3046187c9da52c78a6e1c649635783a1625e0a8cbc107232d62f693190d92b1201342669268b1771984c5d41b18322107487981b0a85b1394a1658bb8aba53fc29b8743081a105438187012769484e82f9212b17314cc29698b7a0da1b420c6c18d06994f462d593d0aee73bc417b8f3eabc303a4af097512ee562d638e864d0e9162ce38e8719315d62c629d904901261d2c83558af8db24e6c36b58ad99ba086466851a59d62469475e560f895e583ac55c09d206562a60eb839caedb00bcbb6531783ae4c5abd1c189011a077a3d2c53b0eb25e8c0cb837f2fe24a743d2834d0d82414cad258a78a9e1d22c51c2311e9562860eb839aaf6f06bc425850f0b814eae38d97b727561e8abe3c71b2f8e53fac4fc5bb2a46589c2bf9318b12f39dc1188e98b12b01341e3589383b25d7a5a1c5a716854ac6a7787030b5251349585873897a4d42c38c5e90cd11cbe0a4872eaf17529ca6287888e5f166439741b7832206dab18c59d26e551ee2d4875928f54ef62699262a18f1bf48a745cb8b961b04756c57326313a8e0c893bc9d4301541f38075285e1922747c32b065a4342321c60107c60ebc90286429cf35e2c080410f8c2a4bca039c055005e181c1f297b1021e01ca700c26931451c9e13887271d46629c7528607312a39e4342826931263804126824f197261cc754989730e2431c7474e019d5a07f40ff800d009617847508e008e4f625473c868504d21c9cc498ead03fa012c1838e00a18f218c7008047313d1c9ec4a8e79314e3a94303963107c2085c342826930e661c402394031d5a4e8430b8ea90e4e19244318811218e3804c5080931971431e01c90c6b14f625473c98a584d24982c4fc81131413a8617d82e71d4162062d39484ac63625473c868504d261ccc38804703fa09a4c4a8e790d0a61ccc38804728063ab4302989f1972085cb1890390c2e188c7548ea507ce628440a88671d1e620432458a1805e0f9c1d8976d09ce10b40a8801b21cd58c613498951cf21a14c399871008e) (ReplayFast.packedGroup 6 0x22ccb9481d71aa122ce05e859d0836525442687cd10465c74b6d4887817a25344a594b9050e4f8a414c367017a167420d875f0f1a1a1421f88290faa5f8a418c191127224b42a39437110e24d42d49562870b207c3b583d3035624542d293cf24365efc1c295711062494c26c88c5125e24b405e849d1b3d20c61e981ab103e245400f801901fa20c41be88c490635efcab881ab0ed60e149e78ea3106203a469848b18836167447195d526e62084b8e483186fa22ba40fc76b07a606ac48a881f10624f3c90d818f320e37346f8849b2f7e0e1416e88b31162106cb8683d12d1d3a8e05b95869be3155c9694dcdb18e207a6e1c19112a7106c24f939c903f007c1e981ab0032041448a881f2ade24741e989150022008c00f80192ac2254c03c481f870606ac40f49578a8e0644bac884b2106610a4a9c59301da0dc48a548bd81d637aa1e9d91f0b7a06dc392815b117a0f4c2ab963e87a70f4c48e48bd917a647a1e9d91f22fa0f4a4a4c313244924a66b08ae688fb1adc23e48ff894e127c45948a589d235121e9d91f117a0f4c0db85bd0e4a056c2a8963e8ea316a4c7c43d3836e1d441e985f50e4a178cc7c8709117a23fc49a89410de2229247fc1b70e2e245447f894911a923fe0db88fd86e64ab23a8c3d327661d340db98f9117a25144c0990f0ea2235a452c9150be217ac47e43d38b1622f42df81b70e4a245400885f10bea008c00f85eb0bc6006445287090b5a10b41e9892912a6235447f807a92a71c5c4a4c855109644fc4a3c6b706e61e6a494c915036e22f42c588a50b7e16b421683d30bea1c942f187090be217ac49a894111ff1bc447ec6c50d6e40c2452c1b70a8e24541d484e12b2e23f449788c5114a24d247ec3a909c2565c45e81b7122a23f447f88cb278a255a47fc1b70e2e60b448a48fd87521384acb854712de257c46b88a5a4ce52521e9c5f50e4a178c3848945114a25bc4c0990f11ae3bbc1e981cb116d2396c2f944a917b0dfc0cb801f0032056cbf891a08ea30d6c88446b38d6e4b021cfc31d262d06de1cf991f12421acc48a8751117a23944a2871b246a5dc4c7b836f0d6264140a99893118a24b40db88ae91cb22f44909111125122f645e88e503b61aca475c2e72385239600f88e500320e7c07e8793122a1adc48a88eb01da3732475c5f10bd61b12472c6b3124222f40eec1dd2ebd238e250849d116122f63a88908906316dc1d484e10b4a4b6a3a8c9210d662454c8199051222243424e875112521c6cc09977131ee1ac40a98ea311811d46c818911320a2434c4988ab06ea03a49bf88310fbe230435ac19103650e7e1cf891d039e1ad449088ab20f6004400f85a301b6641c8cc89108d6b2484c1886b3923a0e7e49086b50d660e7c3a886b51222245424f858f0d6e228cc16961306de22f407288c788fa5d0a45ed44b03a22422451c49f0b1e143428c85c110a2496a42dc49f0ddd1ad63a8839f12422454c8089490d6a216c45197c90d6e23d2451c91512420e7c3a8990112921ad4be49901117a15144519495109620acac948a38dde257a42dc8a3118e151498286ef10b5231ec8097c9117b1bbc4a948a3b202228a35ad9011292245435886b51147239498288e28d6b640435a89470a8a252448a85f10bd6216c3c986c490b7257c38d8765212d1ad6c808949122a17c42f586b522221b1235ac6b1260a163c20d990110b61ad4496485ba60a231a3e2c545266620acab64751873e248448a88ab0ea21f14075885b0d62245425388a30e364b8c1b7977511ca23c4a1288512f2d228e3588915094e5bf447288f111ea1d3c3ff485b894e216c47897c90dde260242dc85b2f9224a242dc4a70dde1d3c25388e50d6e1ffe2c7841b233e5f943ca884b0a1a17023e2c019003e03f445585bf122a0e941d387ff09b61564330841300da03ac3b584a70f8a2394475858f0a7e22e42e080b910ae1f1c08d47c5874a53bc3b584a70f8a4ebc42d884b10ae232c8ff87c70d62046c05b991111fd1f16c7e87c512ad216e3e284a7275e212c42b91ff0f8e1ac49c980bb322222f23ffc3a5094e4f2c3ff80e91be2372c1d294ef0b7e077c88886ef2a991ffe3b583a50022007c47288eb11c60eb406d931511711d46490839f0ffe1d44492884786f2065c2fa80230ebe0d9c17383468fff24841cf8751122a22ac25383a5074e1ffc49789410b1e53bc49a88c50a7e02e42e0884d10ae208c3e398512a9e24b42ac8661082601b497547ff85ae22aa3c8d26f01720d3c0cf4751922a22acbe689110ea224a23a9c55908251d4625385910b8a613c42546ef81da1adc1bb87ff0f391ad60c8939c873f24841cf88fd11550e7e49088fd0b7e0e7c35a875112521bbc48a86b72df91bbe2df88fd073e1ad43a889150dde23d23a8d11103bd1bbec9088e30a8a129c07586b730b620ac42593af2d6a23aa35ac019003e0e7c00880230d6a054cad6891501d6129c2df80110046007c00c98ff240e01e235ac915073e03ac00c88fd003e03f42f582151b8617c4aa486c51b9a129c35b82cb11ea5784c908952873f24541d484e12b2e24941cf86b3b21224a21e9c53f06b6129c2e2884d224a192c425882b09d649d43b98771007215a42b287530ea2181ca5c810b1e2a11ec1e98846873f45f425385bf31fe171442691250b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x77aaa4c1130191545e30a97aea9ab16349fc54d18cd610dc34553a789c613849d354b98bfa1a2a9cdc4e309c24e6aa5bc2432a3d311615c8c4498030adc60054ab8f76030aa46c4e309be14b4290862123421d243875477886e4c1aa34c81510e2219c2ec8646a8bf137c272852f0a425352a25c24f2f39440e26f84e5220550f60219160a86f180c10f86290c8d50ce09582aa96631be43798b30a84301540868074a7d30114a4f53b38f024eca9f1c03d09c2139404e96e69ee71484b0b4345875e0d142584d9584da365269ac26904e240e469a4d73add635cc1378f729acb3594140828904de3c026b2cd5b1aca09ac6bc4d5b84e20a0c6ad53cfa13a607c8af53cb860a603a9d9c6192ef14e667b1902d045634729a5c019003e03ea8d5cf9705923d8a812c54123551e7e29b879f09213e8e390871f2be136a66d48da7203610d480f4e5b8b7214ac24585889b5336a481284331b5d36a621884371b51385e05380fa9a1f12ac687487590ea4e649a58e17060a396a7cccb7f075a2e6a783cf991e0e3e8a9cec015003603ea7cccf992fed4e6643a934b05fa0c047104c3f987e01da9c9c00b29550cee19e833aa71b00a408a8074a6e70f8c4c05333832e4e624f8c0e713e14c7e1e2936b305110262c8854708124b0298bc0bd1b4d4c56378969a87630f9c1d85061813a048424498628a2b0dd483044778a2a11da983c02f29192c6604e8b18a40f164c903478f8b561e3a398c5470e61260601d8980a60b00a4a8b48b18b3622c2975c0a731bd4ba625295e0a5b700ecc32526fa26a5c3a933c6072f61386e1408e1a9fd316ac7f450678b1e419a0f2c27d03c90ece30783b2a4b71c6cc73525382426082912c11d2c7547fe21297f4a3d71b7c97451e78b4a4fa276dc3a91db51bd63b586f4a3430104c6e519f85465342056c0ad2d0944e62d39138a333556c0db514baabe06da89ad565036d446e16b82d1163544260db91e68ddb169c37650b986ce44d23c7d5650f1d425e12995c0a09715449c650478b4e5b4a7f4c36728651dbe0cd876e9f7716fcae141e58cda079277ac0d52e113b6eb9681b69d470244a344e698b4a508270ec5a12cd90ece01d83b29b9b095c0bd82589b3f1c7431894fe9aa317742f4871d0caa350ec5387109a6f3b1c1108e9e9a5f0644a3b4d0182b6335420b4ce1807a4d52658c03d014204ac06c4c29849e580a5d9d4c530d52606307943d03e925e602483cd08c2517c9c5496f8c1240d24b3cf1704563bc24afc2830512351a4aec223044262b24acc2f705f63ce21e0c5a70781255e78c82891abd25364a68957047608e46704957929a337411e8f4a929b0884111822519fd252e4a5821904425e1a4a5c94b045a628a4a5cef104763bd2071c67701c524962ef9886922b52dc71148ff9f7639a41768fe891f7340465882ed19f1238e77084371db522de69c8d4305de34da459c60929f122c625095e8910f14142d6485b8ab6022c0c2483185ee56aa414c2932809207e2c9914a8f5b412c29d91688a27023498744cf83b25a8a1e9c53f21710e160a8802502ba42a20dbc1b7118224541e98513070a2154425908303222424263c0ed2d550e1648e8915036e0f4c1c288c10a2606ac39285f5003e178c00c95810e1261b407e84c7128224d445786f1099d131ec3687252b02131c88589c8898f61b43d6835b0b3e4dcc488986d098d1eb626380e90022007c06d964712b9144e1e988c1070a06dc48a85130f5a20a40eb8191106221544259083103e610c4c0481f8322075c41887252c8a215442687cd074a4f148ec83610e9e47cc40f896e90631c94b2285b112ee25e42cf83610e9e5684379896721ee30a4ac28889321a15aa414c1b70e4a0e14b2287ad0a2623041e981ab122a007c00c80fd105225dc45a80e90de637ea414c8551096255c4c088b726c2476240fc55122351eb640f83d3122a57d435896fd1156443c38a81b71182207c42a884f109221343e685930a8e0dec1e981910bea008c0eb839b06261cb417387ac903f144c48e46efb22a25da289c5f5070a178c0db87250a2656043844513874a562448c8385124a645c0db438587a6245440f83850a2623144689651058e235cc8986ee8a2720a41c2881f0ebe0f4c0db89150be217ac418956f10b60d9c163851312b225e448186a330c21e242d486eb12ce1b1436a86b709ae593c4a64513922a06dc1e9881f070a20c442d956f2ac2164c2a382c72ade06442e0884b01da1bbc98f935712be144cbbf485baade24e449785470836127ca4a884b105603b4983931e90630f4c0c88829070a207c0db89151062216cc1d8b1a90630f4c0c881b7122a0b1cb2888310a8e164c47f85c11096221c70e975106ee257a443d65111fe0b1c37788b69063004400f965101b60b1c00c83d3035603f41c289150be217ac4ac88b512f203a405c86c50d6e34ba414c385103e0f4c0d581b7122a007c00c8269105203f4418955d1d46221c4ac88b51162411c16d88fa910f3a8c0c885470b2623fc8f585c090b724e449788af0a8e3872418c831118a59444654831905209a4008801f085a037445380e9017634c2414c8291062231416388d110b6235a418d56f119520a6ab789112afa20a424f849d129920a605e82692ae20644ab783a5106220a42d48bb3110e) (ReplayFast.packedGroup 6 0x3c7c11d8221324e3cc2785d8291f4a3c3c1828fce9abb35741448f0ab0e31784c38593db27a3be2b59d92915cd4c760eb831d2639511e2d586692d66184ca235941aca2135cca08321317565060eb81a123f95706ca082e92b8165067d482ff1c8d64fe777830f1c1d60a6c148f1f05f23fd2c9ece1f05da31a2c9dc69b0d4253bc8ba804d248e4e2ac9ccc332a3a04c2c9bceeb1ab23abc0f28edeb26b25e420859338012004c070543180ae18a4a184d1795ce64d4118822f0432345cc998f5eb26b3cc411e822519ae3bdcc99c12b00ba64c693886d6b25f384417357c3af863cc411e8cd6b25b1c3cc5a85f8b2571d7c1a54ea1805e3a82ab3c3a92acd36566ca8f7b050a35ea7c0d52b1ea73e047a982b51e793e0615982bb1f0164a6c9497c318e608b410c8f4cb2533c7c11c822119ae649e6398ef6b24b2b9cc91d7c31e3e08e466b57c3845e08b468156618c6231cc8568136abfb57f41369660a8130e9c1d48491036d3c06be1940904da0a1c7805921874e0ea40db84c53229647e2f4864d0e1d645e33e86c4b22b644c248588b8a4a622ac89d2bb2746124ac88d3f1040163dec7b85f8a04b257cc8445958b2a4092c87c6d50c561b62c7bc5a90eb61bfc3c55567874e63dc0db552f8b523de61b39566992b0074a974c8f991e08941118c94991f323c11e8d6c9b2b09bc1368d989af3160ca7692229aeb35d46bc826f1b2935e66ba8f79050a35e26bac287051209c46ba5901a7fe6404b06590d9d5e0adc6e84e11803600340704c699c2209ac634584d89be6132c84cae71d3e3c2411291131dd1641685781fd3203010409858ff85063e4ac7ed52d1e051ba63c0877d0dd163de2628492a2b3003c0108150a0c705248f8906322b11ba6374921ead8b1574c5a91052d8a5e22ac1c177293e560ac73c01500120542c6fcf6d0142257a584c1490b322c248f84f059e0a0a0c7d058c18aa238baadcc1fd2e4a613a7b6c7271eda3aaa7bac6d109ae56e2755c7271d553db61358e8892bf257c74482811aa93d9620f94ec9c6f0104a9394030e8538be2d49261318263b2716ce2d1c5e3dd417d8f649c5b38b471b82ed1ed938b618382ef1c595a3e1838d8eaad709bc1388d40a2bf63048af552d84d609c479a4f1984d60a046bd4e1faad6387a77dc2b51e55387e77d82711e3131a670882711c3d2fb6a968c6917d955eeabd968f1c4531a61418c5f05d631a2a96d52d31be0a2462158df85d60a3c62f58dd8126199c12e58ad8036003406c58a78142439ac51cd6904de3c0abbdc64d22093dfe1448f189e535dec7948305060e388a794ce55061e3c7a77fceff1e5209ac7bf4eff84e23bfac43c621274161ae7bb826b04e209bc78f8ff127fe363ac32c2452225384671a82831c21536e05b9794a9af04640868d28a96b52d414182811b5d52767728edd07c63b8287ec37b0731171e87e85c6a847535c10f822b196945ee31c951e9d673acc8bd949d28465eca8d2c01b29b545ee759903727ea1784b17917a9d674694c358eb330ca0bf41808e7b303e3ae2c35c2eb05de0ba41768ed51cfe607c70351a59d7a3ac48d282f305ea3814c0f8ec4b0cb3ac475982ff1c055276bd996032939618ec0f979f0e855276a4e8ebd1cfe0c0c703549da93a39f41848e04a93b0bf417f8dfca2f745eca4e830b060239f2a4ecec505fa3a2a760c5ab29393ad67428ec105d63ad2c2fc5e10405616e37c8eeea99b53342ba91bcb09f075c0428182ab9b0574ae6579b8b4e153c8af4f17847208bc78b53118eca4c42925c55b24955bbe0eb808d2dde5e6a791d0531e4552b68c48150a75f0c74a5681828f2312b49d78149109a1f343c858458312060c0ad81de84eb361c78782751edd60a617582ef1e71608613393a303361622c0ac1912395197e32f9048b02704f40a8431b94260c6c520580fa07a439abfbc76f04cd4ea629693a8afeb1f5c1c552458ab21c6c92257e58a5a41b48ba465d863e19743a152818b3e4a02bf1d58924764362bd8c4c124f55ebe1a9814924125e8683184eca6670dfc999448980b21224092977eaf0f181c01a83aeaeff029c07f4c9b9936344c0868dca9937044408c8c9aaeeb0dcc1b88acaa06b180c11b9034aea31bec3745743aef21d02b9cc54f07955cb63938d551d5609d474457298b4e4752b8ec54f0a795c3e2d3924891c7238c6a9570d848a5402b84c61d054240e2588c5931622067a3bac5670ad21dd421f56fd9c823432b75c2b91d5d3eb679582eb1f595b9e1f392daada71f2c2879844ad570af47a8569b8d4a0354235568f9e3e0bb47875563b03e558aaaed55d19bd58eeb1d8f06ad0b6004ad656458a9e5912b36c3a7036e452c9a586c10931591e1eb97e8ac8b585c3828740ac7705c413d55c3af426052259c3b50965515ea2b90128a5314a4ae19100ac2f1854309915eabd3212cbac55e18a6e1e9aae4c00d0129570e3098748ab830bb472e55ad8e1a404aaaed55d1e9d56ae8d98184ab2718d41ef55878aa2437aabbc6f30df22d8aab8c15b039e070aab7c015042955b60319462aacb4ca47a852278b3e1d342b987cd224a068c9138772aac71fac31094c8aac3012cbce555fac622d72aaec2371de5556eabb9284a6bb0e2c898935d1011553e18082ff10fd313e6278c49043a2f92aa6c1bf024e)) (q (ReplayFast.packedGroup 6 0x225419383390f1223840ff8f0116522b9c1ad8f2704323d42470c2a9297a0ab22f6c76526321af435c86c1246a0dbcbae871b0b76139cbc494ff0dd61b1c2f688e103d207b4caf834f2dc523860d584e711c117b63b293190e3653fc36591170d821af435c92352eba16ec97385ed11c30d4c9ac45ed83de07a4476915911c217b44735359a9fe1b2c3638657222e5e240db855d07065b149d396b332c6077c76b832906564e04b6485ad126e10ac005939326b15b26b6480d7294a4d629c0c01502b24e02cb1c1b7152216b4c049961065624dc215800b0196080c15559618552592415656b386da07fccaf96b30c763582cafc2a91e025acac92c0db012a35941559924a2b71c6cbe492e70d621b0435c86cb313e2bbc2fc88ed11de239c8ad88e09d5b1b343638ead2541190e3138642acdb0af46dc4f1d81da3c742634aef875259b2576c6c1036d2bae5778aeb0f8a2bb282ed05d2d6965761a996e2afdf0fdcbc156e383224824b69907087f3157438d85bb02b65fbc0e797ed237a5b8c25d856f0aea14f40e083f91e46566acadd387139d65662c081c0b2af4e1c557537995264e1c54a448d8b5a1232970c41b01da4de428d92e0a70f14fcacc40f9a70e03e401259558d3e196c36c59538ed65efc58e56af899a5abaad7c6b7094256baca8c6a50da556bead792c0b29f61b456e594781e201aa472c37f11c965169ef8b38b283396c29e4683884a1a0a9efd3df14795a8e0eb96a2a7bf4f7cca3593986ca0e529efd3df169a653cc9c862f13920b1cbc0884b22aa2d9ac9cd94f27be2d34ca0859d22220644c9c8b66b283653cca29940b29f2d840ed97ad098213648be8aa927be2d344e480b922fa04040738d1f01be0d94b1a82d515e121ce01f88730129522ea4582a8b25b05740c556bbad7604da8c6d18d2f016426c2989c8b19f0f5c362585580126152a26c7430e321c426bcc4b727a251346bc53dfb1724f7c0ed98b9885a1a5c5b05853832225b6c1988352cb1245e0e58ed68be717cc0124697947a2d3434b891712d95ee634997b8ad831bacc84496d92da2ce456e8aa9307e0dbc4298b628f4b1e94973526f8992024cc294b238fda422a4b6cb3912da2b7616b89c892db25b4be68aa892db25b459c8aa9307e615c1b78b6706a665441c58803101244fc8ae98cf16c92a463528b232e46035419496c092db49bc3af91ed0df61c0489a86a115222ce4c1d85ab0aba653c19186632662654c56e896d032e62e4c965953a662198c19185bf32a6065cc5c96c503de003c01081e902a255eaca9c38103be0dcc76c594fa6e22722548cb3930761a84268937715224782937d7d911d249ba548c5ab0ebe134435093772b6a653cca88ec71e3e072c0f98a90b2a30c54578594f8ebe47b439d9342922f1a5c48b8b4cb23f185c3108746a6a71344c8f4917922e2ce49a98b62922f245cca0975d16720b4c5785941b2822d9a591d7230fd63bd248bc75f227a0da448b92510d4216ac0d585bf16462d9c1bb8ed9202e077c26893772b6a0a0c795491783560e0448b926eb29b077c76b594ba83a65269f295fca73f0bfc186939eb28712640db4697969a650c34b9947a2fa2aa234bc69716ce6516ca28b62872f075c1cb594590aa213c4248547058e443cafa87150d621b045ab97b71392651418994870e5965161bd98a0b28745f4ca18aa8accb1324b325943aca2650234bd11116ce45f455486973283164c0c8993986ee41343a78b648d2f16ac7f48f790d2e0d9c8b9875f325e272459180b706ba31c46378d993042621cafe592f864262a2c93c84d2eb1647e350881d0db247b4210977aaa87164caa15215819a4852c84c6630e8d63c622a82b0acf702dc0cf53a98eca065c2de837f25ce4ea482a530186de60fa925c08f24951e661b98798a51759ec980850b25154c06b3d930120b5337610f8cdcb01302b419d5773866e598619a80ad0b114f3ea4193cf2c06141aacdc557039e056c0c2538f8b46475272dc0650a56162472d980887674e3c1d952bf8b7a0b9cb9b86e7257d533ea2e95fca97b011cbce53cb83de07a413d52ef8952533a91fd1050f1101feab3807f026d3cfea5e8f3ea30b44148c24f25aee6389a68bd9291295084ea91821310d11dfe0e5877e97bf0c5447b477f82b603d4941475d9c225292317cf2503ae0d9c3ae8d170d9a18bc09c93e531520c74b30832132821a6c33486a3294e4f2cafe8ae717be1dfc8bb4f2583ae1d7468b86cd0c5e04e41b398a906420c74ca0869b0cd217a435193cb325d1dfe34d86a30efe1de4a97991e8c5f345c1b398a906420c74ca0875d0d3619a431785e9247e4f2c042817502da0604c7898f3282e4bba68bc36731520c743ae86a31e4a345c0eb993932113c9668b875d0d460d9cc54831d294e50726b3cd6704fe0a046cb4d679e4a0a146b34d178eba1a8c1b398a9063a529c9f28d16aa5f154426f945b2b35345eafe8d16a88f1b7c391475d86ce1e24c5483210eba16a4a2094470db21314a9786d1058e1b123aec36731520c84a2386d9098a54bc368878d2bf21d7436257f383025fcaa97c7890bba17a4a97870ea88f0d9c3c498a906420c74ca093bf0cd254bcc8f53cb86ce62a4190831d328213449a186a1321e511a799cf331aba0a0c9e54f3385d60bbc7995829b246) (q (ReplayFast.packedGroup 6 0x6104bdf910713a111b6236832309e22ac41a981910a7e41c457c86eb0ba60b64595446d89e21dac23698412f7e2c7416e89d088db0d4c5b6846d0d221f3e1698af88d23064429f91df25ed11b6278875f11e623d4b62814906a61a443e785ab08da47b4210849b0dd611ac8b693ea8f9f0524569932f0f222b2c4d584d7317513c67b684f116e60d6c37c91192dc513c66db989313a2640c2cc8ae506a62b4c0a486f90172067c90687cf159620ec40c84d30cc213c40bd96a09edb3db40c88db732064aa48744fd195f20b7c4e84f6d95ca0d6c0a4938715be640cc4992a915a626ac7058aca976f1c7438c95f088db14fc2cc85c124ea4a3442686eb07561f34236435780e60d5c5db4e0b81724832703c5370cc649bcc584c21862a2be21abc2d706ad2f168f085d30dd644da374c31515e50d5e1ab91f90dd22f14189837313960d4c8a24bcd817a27a25e2d1f9135a4bdc375913713951ba63bf81b730ae60f4619815b0aba16f42738bc5179a54c21abc9d1032e056c2ae85bd09ce0e0c0e59857307e60f43bf95b7041a06dc5e28bcd23c20d5c3744bcd8d465ef42e9856f0e6e1cecb53853d214e1b42374d147032e16f4273838323c22f340a48c21124e1ba2610c329213e5e2c7038e7f1da21d745ebc28f1a991ba60db8bd70d221a6c8ba8c21064e1e048f486e8984364ac6108e0727ea44225ebc7271c16439cb92972c979b1d7c89e85ab0d420ca4ada8f6c978b615c0e5815b0aba46dc0c3930922b2618c8d781252d8a1a4436a90250cfa0aaa5dbc4e7176e2efe0ad81cf237a15d40e097ed09824bf4c188f232b364cfcc694bb7976e01cc6db8bbf05ae656a5dfcfd316d526b616989ac976f01cc5db983d0efe60fc1b78bbf01ca36dc72b8b5d16d6127cc2c4bbf977e395c5a94bbf977e4e1c5e24bb789a260fc1b79857032e56dc106877f0396041c039838315220db48ad8ecd179a2edc047921d0cc232fcb928ecf26f22eee324942f00012ede5db8e5716912ede5dd9387176d2f365e68e5716ba128c5b54bcd9fa22f5c2518bcca5931adc96453cb836e47a43a086570d9a1e1c2bf9223002e44229d3c54125c94e6e37c80b9306e067a906d7a1033d477e375907088db16ac35091ed0f12160c1a7846ca2db21040589792a2c719842ac954a88db5a44236515b86ae0d6c5945151858a619a88cc3711561441e3b582dd163943a65aa97af169541e62d591629faf14f431c97ce9fa70dcc72b4fd1a70e2db272bc35b0b321be488c92e489df20fc2774db796da4e1c5b94a8f86e62ac2039c3531cae2a3cbe9855700e65b2c8c38db71559395e2678a8f80e6395c7e8814910fe2a3c37585d386d2174a7e8c07316d13ab633296a697ab1be45ea4e5780e645b489b8b689c531b048ef44c7a106131a6f0c2d7139936de5ad89cd2c622d4267ec35706b62c72576c3ad158d2a3e1678b2695172bb4936499b8bba196cb0c43879ffa0e1c7ed49138d860b9a2e5c5cb22d1239e1bf90548bdb4b9c2e5c37f0a764a721fcc37f032e0d32039c38309ce5d742f684cf00e617942fb915907f2456c92d43f9b206003c00e80db03da07a400b87652632198475686cb324a0aacad1873b274d01ce2f684e707f21d9498c86bd0d721ac491a836f0b9606dcc8184cf2eba1c6c2dd85992f9601cc92d94ff2a461bac47386850c324e6cb1986af10ee49ec950817b02e25fa42ba83cf15160d3c15085b512261044b7183ab13362a3c54684a121d12a2e1a582e327ca16d40a483532dc6395c69d81171335239e27385ed07f21d94039925b0dd65d7498c85cb0d6248d41b799030db2134c473834f05a6244a494c03d1c7a036a489c1492dc62a3c54696691515239e2f680730db2134cbae876526321c6ca7f925b0b9606dcbe586bd0b76239cb0186212c5e0024bbc83df2fd25552473c5ed00e61b64269925b2eba0e0c27387652632548c38d85cb036e5f2c35e86b93206133c2ae85bb11ce46fc2b785752702434c1a5891305625294a0a491381be099c4948e3d0b69239e38d84e70bda5d741fc87652632548ca7f85cb099e04040b8814906a659b471440738b9606dcbf5927b0b761c6c2ae838309ce0fe43b293190d7a198488384e327024a84c81931f1d5a195cbe584cf020248d41b7975d11ce5acc90686eb0dc601cc1a7832912265924c0f8cfd2dc634e618a8a8699fb04040a496e31a7236dc169810b1335244e27382ab294a55ea039c8e104c2244cb24981f2f3e0d4c80790091a1a63940398dea92270e0c1589079294a00f41a995c119fa3f5c7e88fd300e637822f6d15109ce45642fb85e50bda0e0cbae855d0b32244c39d915b8e2207b40f4800f003a456c35086a30f020384a0391e0a2b707b436c915b06d265828adc1ed03d2003c00e91e11aca556464a491383da07a41c1876526321c6c3a086c712261e243c3836929c235948f0491387061d9498c871b0e821b1c92285f703da07a42f286bd0d8248d41b7915b03224e9c47082ab069e02c40d287cb21061ad40768912a74f0db49e55151a2a2157438d975d0bda239c3a086eb246a0dbccae492986da24a29bcd4231d294546bae871b25ce1d9498c86c1036e15742f688e70e8245441699378a6b3112422c858891db05ec76b48e78eca4c6491a95230d8206dc32b873b0d8e) (ReplayFast.packedGroup 6 0x1a44b0e835311b614545b2838b028a0c545e28af091b72d845b386918aba1c6c928931b2f1a1ae435e81b711d2441490591f6898f0644bfc971883631c0c2a7871b26365df43638740834706c43e78073034512ce38d97c90d2249120d1c4b303460e0c0ef84c705ae2baa42ec7cd224a1dcc20e86eb22fd131ebae97c92a461b040808e9f057a3742259c1a306a62dac2598b6d21ea272a259d75d2f9248d437486c106de131a0d1caab1552164c1a9855d161e267c46d8aaf11b22ac472b8aa50966212c426882b0f9a449487b86eb22ce13fcbcd8b1f028a2a8c1d58b430346067c2578aa70ace4aac08483ec89672174bcb8aa3154e19842594b0faeba5f2491a86b90d7a0dbc577913895d72744c2589ce8d2344ac86341b19a721f3c5878aeb03622d24348853b0a2605141a98ffa96930d4c5a58ff716d906c65878d3903622d24348cc2106a6164c28a984b06ea44a43484c218dd25fec5b54b498a9e0c8c33187470dd621f45b583530d23164c28b87cb109610742e181450a8a1a445a441b19a721f3c5878aeb06a606c45a5cb6d184245b418a951483631f3c5878aeb06a60e0c1c08d390322153c04683230cc6097412d87470dd62db45b991191a0a0db415081b1028a4d243488215169618dc2a28f1d29962d7a0d8c593250206c44269846a2db164c0c891192fe93fee1ba8b650e2a0dd40c88b6b0b3e46049424ff78a7656a42898145083a2d2c3e68545324d34160838c21042e0234331825d1a0a3fec5dd83e907ce0f847fc8ff709a24272610c59303221f5c610838aa2a306dc2629408a257153c38286570e8134e63e78b0f15d62aac3e78d38a04b1344b4d4d3986a640945588a8f155e164c3a78d3926b940961a9854f06462ac41b98aaf0cc644ac37587470e2a56a481291908a2f454428b5143893a4aaa348c08f0cc24c4c3484aeba2860d4c8b6975d0b26064491a836f2f921b04358871b0a9e0e0c3eb838b06264c8c88b86570d8e5acc548831515d545b6bae82d315e5456e3308690898f06441c58b59098e200a8a1d75d246a0dbcbe486bd0d72452c1a98aab0b2644e669c838b101245742e185451546491437e870511b217e288ec6c12f9140962a28aa29b87053c1e04db78686506c1a44b0f8f9e01cc5878b6096cb10740d887cd0a1e649a587caa916ca612c5b381910d2e164cbe4975d0d82254c1698b0e92c30d6c94048e98d2e164c4748dc312c11f3e3e78bbfb0d22efa4d6d0530d851f3e3e78073135a2b742d487510e065ef46db932d26e222a24d6d0250f9e01cc56e9109135a0b5c4e749ad85ae26b272bc35b2f0240fc82f884d0756051489297d70a0926b61ad854f1cae22a43a788ab135a0dcc4e283232256544c37582cf138e198c4db87470e2a1c748c896190a8a07e44e184bd258d395e2a784df032e16f489c85a7115222ac4d683731cae0c8cb60912aa2130b5c4e55107af02417c909903f109a05142b483ab224a5bcc3b9503f81725e04909884d0ace208c81f50e98d824c62838d1432f01415e032848f2efd40963e797cd05ae27427e9c6391f3b137c89c85a71edb41ccbe843bb897a0eea72bc71d22ea41cc9534851893e2144a134bdfa44e16225abc6350a79242ebcb84a727991f3ec1887cf00e62d5c48583531cae164c0ad985703961dfc8779147036e0dbc5ef838b26ba200c404874f227e45745ae85c30a1a251a5efc31317be42a272bc35330ae072c3bf90ef0dd20dbc1c58803227e2dacb9a8b58963f15d40c7920092171d44381890b09fe2c7a5abd8b9169a2d843bf8b5711471adc451982c9b6f454c38185a909be16f40cb875f0f0e4294c9d4b1f89be16a48a994ef009a05342f9c15b0396451c2de81970ebe1dfcadb85890be610aa3e7d7cd30ae1f3a428c8510b8926960a68142921f124c0db490b8b7a065c58f48f38a7a01a412a44f1817241f2039c2d700e50b662d196ae80e70b644e684f103b2155c8a4807312160dd403982d911e5242e27881d90aae452403982d912163f4c570490b89e2076403982d921de0dbc479ce5716dd230e2d8934689e30d4c46184f106a6230c0398373228a4104425884d05ae44fc3e682d911e61dfcc0548f386e60b640a491f31f3a2d6a039c2d900e62dc2461c2d916d113c616c9363155911b61ba8aac86af156cb4b42d986ae157423682d90b6e640cc4984f103220dd40a483532dc6482472b86eb0f9647a484193830d6a054c07288c32b46169426081b727961c642d2921b0ebe5efc3c38b1d243e530c485920d121d230e1a9819124121f2c4159083139e2d4c46197af16ba415c5a444f1b126640c278921b0ed65efc1a98149163a2234aa38aa5241a2a8a446c9a5134602f490644f1b126640c1a98149155e2a949cd899e85b311b41ab84f1304a23cc3af84f106ea06440a483532dc6482437587cb0ba647b48418b25169e4e0c05e97af0a1e22345a283ab0cc2491c82482d915e52f162ae832326624cfc29d97a291e713c4c1288f29597098c47048f386ea395c5b544f191e613c247ac661248e14dc34848f39fa62abc555821707060b645e24691811e135cc1144f1950e0e0c191933125ee1bac27881df267a051488e8aaa89e30c8c998853b0aba62d433184e7011a097412d8189009655bc0a8446d86ae01cc278846d16da)))) (q (q (ReplayFast.packedGroup 6 0xd6c48b89ca83470b5c4a383830345251e1ad835300e60c5c1b987170716472440189f7227e1dfc4a38bc8834747841a9836903460e0c1928073062e3f6a8e8ccd52dfd2f3605b8bcca333037c2d394a8a29748740a690c8a21344248cc837f2fe2452c3d2926d06d21b0497391cda66626b4ad2514b87065fc41ad88e501ca413442b880b109e21244269125109620ac039854705ae0d4c1c1914b0716273cb5b93b705861c5428c848122d21b044e351a382e25a728ccd10905ae27449808852a2134424bf8919786b62db28c5c6c1135a434a884c35b221145fe1b98852a08b0354b704bd38b3216745a64bc7898237c25dac4cd1be12b5606f8d9891535b5c09b44ef8a861bc4277488daf72119243ec1cf28250d6e1ad887d216e0e0cca7807290fb223416b8073062e0d6c38b91dd139245e40ec84d9231e2d3443e917f15b521f62ab81d90b9e15d48bc8b4d0e2e056caba957103820dbc07295b1178e106c35b887d23462ed41e7921d011e56ca446c8a90b4a1dac2ab82d706a60d6c8fc8ad52d624b4c0a484d32f7e13344468b1c91530b5c45482d706a60d6c0398ad50b3247c48e5883b0ad2223caed84cf13512b5626789c89153155c1ad807302b6073cbe9922b06de22a48f8884110162b52454c07303460e0c4e48bd3208a1bcc0a288a915a933f697a94c686b70d6c90d936f06b61d7c3b5854b0b42137c2db991b2d0e5efc8258b1d19fa38bca9794c323071d7c6cc8d690f0236bc13b96611af546069f08348a2ff0dccad84d01839634023ffc49f0ffd45b625093b49caf19fc72b514f8092636a8a5c3171381450ea04946091b3033446c51398bfa54826adc2891ab50ec630083b097675c945d9512b894257521fcc76507f144a614c98a6a06b00b481a510b886e5e1a87ac7192ea1338608e8ce08a5314ec29440e38536038a878c12325d543aec8192a8a18f00bc9334e1b8c06386a85bd10b00e5214e4298072949b4f7c5264dc38aa2370a84cc4bd23fd413642a807283471c940d14ffba6361ae435e978d036e44127fbd7d500e53f4621691968fa3166c3e84fa389ce60d240dc59b10353c7605398e09caf63bc1334de1a812606269cc535231534be8cc925c9a0b4fa485b44f38c4213ca653c6193109127624e93ee9843189c9614bc58b3e34ba1adc35b23112aa69ed810d31ad201e2d0854b05620aa405083bc86b72aa4403835b039e2aba554caa906b6646c16b89fa96cf1b8cac34b5ba07a0ef21adc1cf32362aa416b835a95ab47340394aa995aa498c26c96cb0a96461c0e789cf06a62aa45574b498216329a56ac1cf16920b5c039926309b22b54aef4b49a4c613640e796cb02024ef493184d900e6073c2a5899f062e5b2c8c38725169205bc0b88b4b9a0604346f24b498b42152c2db84df298e4364ac39417213a4db438f86e3001255ec1ef97e8900f0dd40398317318a473487d8145100e143c86c884926bd0d6e4cf835b13a12b561b8899e878349849954073878201ca44ec0eb15a90f0616b83c090fb1adc44e894687830f042d096b1034627321adc35b0b3e06441ba887d0e9e1bac86c814521e12bd69c783dd21812bae05893ac95471a84264897d92a6606a4b0d27315b923662689098918f1aec131868290a3129c35b88c68f9f1adc428446da8b6520c15543c1834637840d183c111b211b403985510f9e164c556851506a62d941c5814506260c5457a808d03124c4c0a98ea327062d245a348d987821e4c039855103460e0c2de815b032e072c8a388e92c7e56dc66a814d15d50f061e088d892a7108c87583b509920534b4648d9834637823ebc1970eca0dfcc06875127a90f0603981a307061f3c4be896111b20f045b381a306e206442c987d700e615441a98b65071605141898b4b12a602345ad818926261b042629497092e054c5a380e50952481a1e0c3c130762a8a1e0c4d100e6169c0d188d906e206442c987d7229616ec2a884df06a62d941c58145062651b41e090eb0bd217dc38f8aa30d4a0354924846b2702108c01291b32db12d9e0d18b5092fb15442de815b032e072cbf8914711d258fcadb8cd512fa47425b1c6c1098a5dc47d186d496a7106c8a14073834601cc5b14b4b83460b4c57a4aa3859e2a8a5a4d0830a8a57a258fc5452d692c3e6f58af1856e3dea575c91f00492b760ad81cb228e56aa551c1a3164d25860d18b70924f0e9c1d4994291d3056c0e5904491b3068c55647cf83462da2374c7030dd11a4638d912b0dfa23620d1c0730f9e068c47489270e061bac93184c132062584551887d0d220d4c554d55f16a525862db85551552137c4939263098216848d391893126640c4b0873702e25fa4b12800907be18d4be48fd092c325847e84aa99546498c260989332065d741a989d116aa58c45af4aa3b1260b5c4cf49618eca4c643659322924f62f4c0b874291d3624c56e48d9a29e5f22455d073031a17e2454c96110091a462d096b1139e22a4455934e898f43047ce41b183b2598a0d1c7cf03461a448a981450e0616a426388d9036223a449388da91d306442c98375209a2d943a6922091b3236446dd4ef0e060e94374c54f23d216a48c188db22a5131e8a981450e064cb40d886e91556597c1a984c716d9236ec9d875f239d1a460d187cf00e60e0c5b085931552) (q (ReplayFast.packedGroup 6 0x1e5c1b784cd299a077497e97b113462b0c4588ac4899b076ca6692fd158d040e0d184cd11ba040cc8195a3000e13045df8b60820723744f381030b4a2f1c8df8a9f0322001c7fb91cb17b12a7e0038b2f169a2a76b188b8c820709a41e0918924c6646cc7588930205279e5da88dd84d20db44f388dc92fb04fca5248dd84d20db400388dd020e61b48bc81d9174a2e1c8c480bd30021c345978d970eba4a5246ec26906da25f4134836d000e5a142ab922d04d20db41e08dc311ba3c9c05b8d9908b6036480780a12f8127be54f8bc491bb001c55344cd8346001c26688dd13de4434c2081cf13422ae40a480072436640c5598e0b1569279ec4989e693df624c134836d13cf09a4c81897d81be224c6cc48dd800e25f47e9910d039e23724bec26906da25f4899800704d207644d080b732062b524bec5a1039e41ea266c1a3099a071a449c00712f9133644984cd238a001c0e781d9157a2684a6d8ab891271334134800706da600438688931da925f605b80bd13a9224e00381cf157a2afcad08ab8899b46241348007039e07644d080b7099a2ed400382690aae38bc4d080b70b6e1d7c8cc8102899b001c55e85a106da2afc2cf874f0eaa1bcc3b9836f11221f4c0cf81a5028a063c5b3958721b21b841a341038a961d7c08184df0b4a16dc90d968723065f8a0e3c1a3038e13345b6481b819a42a40ac815d24291dd61cf808d2db9133626681db0eea4be43e881db06fa49ec24d913327be4be40ee881913f663a44f789e70df21a2494947d184d2041c05b94928eeb0df4ace870d27be076c0a489470eea5a8c4e8477584d2041c05b8e0d1aae62b4a5244cd800e13343ba984105a2277a3bac81b099a001c0c88ba90b3e1dd45ce81490df2069c3ea88932c0a1f423bac007175216843ba907a9037001c05b80bd13be45e45c54775800e07644ef80b7178a1dd43e8d90317151dd634487d0899b001c5d384cd000e2e9cc368557000e277c54e8df0899b001c0c8986d13be472c5ce85a1016e155c4a289430b6e09a45d4836d0b3e1bcc5e287d511261dcc3b896050e9a1a145c591991b8613349d68d9312fa2e542528b80838f068c003877515be45f45d140a5814a071a3bac35b06fa42dc2cf8ae32b3a4f7c0a481db22fa37bc93d8ad3093602f4344881b0eea528a571c35b06fa42dc82193df0292155c8be8ae30a865bb42b49063230e2b4a85bd17d15c9410eace835a86a7039c4e841a386a6068c59249759b86131a0d1d04312ea0d4c0d183212f520c841b28fdb0aba62d40d590b72662198cc5f90fb1bd6039c4e550fba69604045db9488a16f083c7a8822115e525d61a989751649413685b8fda92eb410c4ba93df06a6068cc0a8b6892eb410c0d1835312ea413285bd5fb1ff941365b6904d16d12d9e2a88b66a09b0ddc3aa8b6a96cf2d9c8b2504390160d4eca983529fef001c0ec91cb13b52d6e26f8b5a9fa763449a749b9a1a65702429c3771ff90d4e0d188532b3a4f7c0ed819106a62ca49b389b897b32e1c5e8d63117212f268aa87ca965f2e64c3689c8953b001c8c384c116aa58c45ca4853953a0d6c429800716c2640c2aa8b2f25fa19840bd93d9177f001c59a8bbdac622cda429c313064a001c26789c10aae001c59f8191000e2cf4379922910a6143c2a488891666420c0499391292e2cda54eca9d000e640c8758b2f16c3624c4e04b2f800e2cfc0c88007166a2cccb189367166e5a1c59c4aa7967a61b44e04a9fa38e214a54ec00706b62cf400383770eaa2cfa54dc2b71bd527de8399180937b137c7e9499b800e2ce24b9c007167d21f60038b348347068cca9887d12e525d62d4875f30c125ce0d199531015068e00381a3163625cc8be8a9c92e7068c59480071636076cace89b922fa2a7c9d38a9a92cb567458d49638e2e47724a3c6f90dee2f62481c6f910a7167c87b41a390a6068c43ed17d1555214e0d1880b800e2cea3aac6f30ea91d5ebcf8d0c8eab167c8d6435b800e2d020d1c3530346001c5508007177e2cf20d1c1a306a70d940ed8ed683471c940038157039e4624ae5887c82af001c550415583f2266a05ad01100e755946f5400786a602d4003904d10ae202c039831707160dcc0aa8007209a215c405807303460c5c1c5884f1092151c88c836f25c61c5439686eb0ba60b3c54b4155800e413442b880b00e6068c4278849109a4494425882b15620c5c1c5836f0a8e2abcb5b93b705820b0c38a851909021e9c3608aa6816b001c1b88852800f251c4818073062e0d4c05a8375032201cc38b835b22620e2cae997192cd615843ab875510062014287815502ae051437598672ba21f3490c8627034a17fc01880990a0642dc4b18965000d02d61ba8ff7032201cc1ad897312ea0d4c85b90fb318a59ac5e8850f028a1bac2a880b522ce2ef2109cc330425240e4de82d7128e465c48181a315de1d642dd835b123642dc5b085510b524f54a3d97bd064e0ca45928e2f24865c4c92f92412a5e35924dec9bd128d22a626296f12e0222a24dec07306b60dc4aef8b6a928f0d6c55581a3a21245fc0d143b986d20ee20d1c2cf0346442248bc1b701ea559a481c35b1395240682191d0834701cc1ad8317032e0b5c38b815b0346245c4808903137a47740e59147011a56dc8e88b2e922f0b5c4a3836906a6) (ReplayFast.packedGroup 6 0x366401481131e4e5074117860f03520322884d0090052044c1448607086e03243df87c321221ebcbb694d1201643ee3659010a1e300149c650b7847a0ae47bd867707ce1804a83886310ce1f843db8e1b2f323c9c6f5829721ad418e1f19062a12b032484a9520a0c710cc30094faa087186c9794ff787d20f94805810f2009387615b8bd79bd62c3e08f8ed695db0b148084a77886a10cc807988d2009154e2a98a3e917b5e7c15845538aa6136445e4a5b82523b5a517c12d1dad22f6c1c85538aa628bc45e8d9914b6390401e8deb01b609845784a5b917a36642a9899313ce40245328d0d021a37ac04e949101b64014004800d008a011c53b8a5b097a03fa53bc3ad14ee154428290d3287522f62a9899313ce40245328113021634346f58059117a3df425e900f2efe2b4636489ed93c63dea45ec5531326042c6f58ed70226343453289e7201228bc7e986c920222b542e4d0f105863ff22a9c55313da037c6cc85c9130e3654a0e828900825dac80745c993ce402476b85c9098246f445e49ed8aa627b44c78ad1234e134c2d0900915da36647208bd7161d2bb67be8433201e50f48024ad18aa62bb46cc8e4120865ddc5684aed9fee27b62a989e72012134c26089ed1b32390401e8deb01b65ddc1308ed72ce205bc8028e1d158a03a45318a6d075a29624f6c9e7201213042a980b1021637ac02c977f1ef60ab436489e28aa734342a980df1b32044c4c789871b2a5074144900f0c3a19dc357921b131a27b484e8aec8aa7154c6cc906309a640244f3898f17ae41ee05a8f7a97af098414e80db201e01245eb5063a08613048318deb18de31c415b82c11dae3dec7fe85c93011418e82184c128c9410e93190092682279c802898f131a0eb44e445539a1a044c4c78ff70aa6469c26985a120120454219900f200a1a549868f27045e26149b48665292e14dc1eb86d7117a4b9c3624ff7931e3f4c4f684c10d9222f480888e71efd1eee3dd80be9fa702c480782b1086e2f227bfc9910d6e26627bec435086e4024705c401200927b693189ed2011045621a8114987340442448dea97b3026408480be822b04544c74bd7886240125e4d09d20092f16b7b8ab2977f0f8426d4bb581225034332945493db10d421989ec96c3597c59d4b2f81b602845784aed8d9a2b6a571c1bf1dad2b7e15f8f5095b7507c8054ad9894249dc8974ad585723dea569cad301ce03b44eb4ad3934203ac55b4ad1898222f24f3c117022204644f34ac99442210c51148bd959222f23abc2250432088c80587571e4d2b260808deb158f039c0768990917b281c4c1810111792b165028a03075a2822561cacf15da2b62553ca6b075a298205ac2b3056e0ae405a4a2f945e29944c980df0176366254fcac9075a2b6a4f6d00f2d2640124f3cdeb2dfa36624f1c2b92021268e05b80bd13d9246e003859d0b3e2e222ccc5992382210441d87d5111e069c2b4965c91bb167cb544853800e268405c8ab4904f0bac7d447978e4e3b423bac2811cfd13be7688bd71cfd13361118ef6873f0a047bf4397800e2ba20e3d89b03fa012c0c141a3a7ea3972081c1c7099a1e5c08181a3064215740eb8269072e4c74046930b073e647c81c439f872e0c842ae8774872f0c8413495b915e607ccc1441c78f2e133431784cd0206071c0d184ef27be214c1cf83970aa209a441388c30ae615d46cc92612742621c35385e12cae1412413cf271b3257f414193e5201d0e5e1cf81c7020613343cb891b09de4f7c0d182690b4e4abc461882713c60e5a413c5a709be09a4afe8c7113450e7e0e38103099a1e5c27793df0aa2068c134882717660c741cf4827834613340818827169e09a446e831d16d62da457986f30d1207cc79c8ca71e6923760d184cd0f2e071c08184ef27be154441388dd314127862f0987891bb09a41c68329064e2374adc839fa63a5bbc1cf903902ba57aa46ec26930d63c2c6538ef92a5a52c2413c1c7020613343cb917d104e246c27793df10a6068c13485a7255e230c46e89e113c70c4c5b58b6931962d124f0c4ef27be561448d81d710360ddc6ce48ddab0a370c2d384df03ae0e34193832b065a55ec785814d2c9a0e1440d842317fe1622277c59902922dac2778b6890a7071c08184cd22fa209c0d180bd169e09a426f85a711ba230c42980b104d230e4a0389a3a7460cea46ec1c7020613343cb81a304d2169c46188dd06262dac5b4891b24524abc2a48b4491bb075c46e839a9207056485448dd81620ca414098a2904f040c5554797904e133408181a304d2237406f8bcd0f2d23762669651104f040c5b581031396068c0e3882702062aac8be84cc91871544930915e904f2f245e244b98972107cb8291d490170ddc95a98428fa31984a3c44cd9016040e0e381a302060df4266882703b644cc9ef907b0b164be419096a30fa2064413480df2f624bf47be88c313da27d498b48c389ba1d3c97289030a8222244f088c313c5209e0ed96d12b3a5a8c9ef814904d2037c5e9870d0fa227cc6d980bd13d613bc4f644cd86fa13323cbc3671b311336b68959d27be076c13484cd0f2e0c848be8ad103ba4bf405e80df26f62b223cbc2690e1a45f4c038ad12d4602f406f8db2899b56749ef81492da216640ed874f25ca240c277850d0a822224448913f104e))) (q (ReplayFast.packedGroup 6 0x279c002843301920fbe3df87e322c903767938005021e03746cc83ef07c2102c805860323890fbe7938005021e03746cc8033283a623480291650fca1b243e09011218a37ac15c81999ef6172476b4127805a503c81a40059a1a043c2a98005024e3664306900911920fbc8058411047a0e94986854d224e10541eb84390806066433b8d94887323241f081130052043c21c87bf0f6a00021f7c60d201228ac6868005024e3664464918307de4012515c005021e0a5c7bd82b9142f1b1c80848c9a13a401421983e514ad18366868005024e36642e0900b021e13dc3649011216e498480244f7821e0a5c568443984d20a5c05f809b1ef5100e30e81e931ee1aba0ccca2b093e28b2093c0050d4e3dec08782a3008e4a9454d40059a1a043c6378c711e4e08bc093810708720f84002900911923664a0e917921e240143f283a50c36386ca7a900b0c1a100c809874b1cba50ec18181ef0dc63f6c39d92590e1e4fb427b85f905ce066485248c99a1a049c21c800507c23c9c50b900b08220124464826924ca57f2464c22f005a232481a4a17821e65248ef8f2691931f943db8bd6800b0f840838f27045e00b408788c91b3250748bc900507fe402c3018e1b235a1f943df800491933c9c117802d024237aca1087b30f721f8440086cd2016180c81a950704d24784afe4439824e041c6868f27045e10e480488671b32507409988c920160fa470d90f10fc92326a0e8d99020e3c9c11785531192295c50b90f114523eec3fc80f505c2502c3318a0314be5ab452e48c9821e1844083822f005a154c25484a307ca23244658a19019228ac53190050f821a5435180f50ca2198c91d87f92d8629a45028a671cba0c3c1708a6b0b22569a433c10f27ca41ea21cc1271a1a3c9c016810f08723664a0e85c12016296c70d45c18d9a043a25fc2491ea110e60838d0d1e4e08bc8218121200a37ac02a86cd2016507c8fb8269097d049e6868f27045e043c0938d99283a044c4c3898508720f848bc90050b82402487887e51c36199480545c187c20ffc43344398aa6263c2c7810f0d0a263425485452012170442686cd0d46208c892900b132e0f9c21c41279e4e3434087855301be09a409383e1179240244f3898f093e26441ea91df32692f2679386cd10cf402c8cb9034824f343408781272012279c7fb898c824f1b34433900a822b0ffc84e410f821e36648078289024e402421a8a2b0db20ac4bcf8114965f0af46f54115821e36648078289024e402421a8a2b05621b6430b86d5022a041c686813300525c340648f510f7e088c8488a19218e07dc33283c92009049e08a812722323432093c49b022a041c0878d99201e0a245978bc907c2424c80283ff201608f409390631bd52f260878d99201e44245e44b2f9b3200a480782891e4e08bcbf38a5b8fca1f045ec8deb024f049c76b4115821e366480781152012279c21a898e822b0454686810f1b32403c52d82b129e640148de912e94b70454686810f1b32403c14485530b7e261c515810b086e3df46f5900509b62414a444115821e366480782890052044c08a898f130e402421b8fd3055a40141f083ff201617f411e943120c63d4425e8deb145f018cbbf410f821e296c0878e411bd600f4597410f821e1a9c0238f7b1c3a28ba830d70d241928be90980da821f34348078f27005a08bc14188b30fca20543db9061145e043c1f08bd7a8422f5a830cd0d201e3c9c141822f11661f9c40087e50f6e205401680df0552028406d80450092397480290c72012486480886cb2016507ca1b94211ea241846f552199a1a0a0c11788b30fce200430482bf058a3d446f592192016507ca835219af6a09241818fdaa41b0acc7a840dd807a04ac906960901ba3dec909c09d1535483614e8ad0a40319c436b51ff805e1804a10942f2a0d47de79386031a1a0154117802d200a507ca1084bf0f7257f4400950723c318ec80851df845e1b1c332901115ce477614e8ad4a32f180c117919690cf3c9c3018d0d045e00b4364901120864014a0f950710c6219c3f087b703ea508413495fd23975d6c6f54039875e00e472e49e3807a04acb4a8f7b13c62a6a8e4c03d025654928e3c4311301278e023809d0242037414a8f7b05663d4483089e2821f403c80490c7200a043c36c51c1857240448dfc2b7056637ac7a882432a0143c601487c10f6e43c405f506380522f64aee9420800b1edc05f800500e927b66cc9009022e27b41348d952a4e402c36b9063257602646f549eda38218044f6900aa37b0f847be860722160a248498815238246fc08588712012026c6f591bd1ef5471670d8231232f1f9c4009196a38300d408b8433272e03228dfc035300a0eba8dec40b0912402c89c9010a35b08f44329197aa0e461e3649010a3070f8468681132126403c1d5841123023dec33282e2a3030acc7a882b70c6209148bfd0ad1bd5424e01a8289086e442c84980c8a2f3366408980351e4e507411781f5097e1f94002950e824b049404a515f806a29dc8af87bf212227b4805860107c60eba4f6c6c71c2627b28b2cf2703ea386c10c900b18e63d428afc11714ee0322897d00f0c0e0a2401a85530b7e136c8978deb218a1f0c3d794d120221afca5b96aaa25f010402c948904a2025288cc12f1dad2fe61218bf88353) (q (ReplayFast.packedGroup 6 0x9a4ca580410c3a10e204cc19901320ebc36b4099833240240398005085a3c9c04c900b046206060c08d9908c24dcc8024099813237ac25f96aa8133404456f8099000106660398199230d06a61008deb04865aaa0ccc07303321874000804105723dec14b8438833301cc002845b1b32114c8028001283a0fbc0cc901100e6001422d941d1b32114c8028035000210b486280c71bd6026c2448f7a833301cc002845b283a36642299005006a000421691650fca1f0486280c71bd6026c0cc409984965ed2039c4230db201cc000809920222fe40d48f508133403c002800100e6108c01c8d990b820a24805842d227221c43e08adf00820014216805d0486049404a8deb020e026406245c1800246f47054039885a115401c8bf91ea20acc7bd8553852a18ea01cd0052016404456f812b0082403c02e8243012a0f8401c82691962642a01cc5fd184244e411d886f1fb642440ba8038884701cc1d7d79f0001049602c81248303045c01991b91c3501ce0c080730db10606807807320123c9c14186090002001421681811b320ac42348117006653a406490950b4e1f0c808846b0f5e108c345866d21123dea0c0c0730002001496a8f27097e3d4415f9011057a37ac20192bb000a035433e80a103da08640008c6f18e2016482b9225012e3f6c129816d030222ec8d7853d004a5c2c0ba86e524e5025e15d8ffd0672209a039d00f1e4e0a0c002842d00e636641588033075e3d4425f900b0462386ca7b87e50cd619b43e090111ef6031c04b9088875f00cc141860900020014216821912de1f943f387c10f5e0acc1d744bf98e600021d7d0c52a4230e47bd4073a01e3c9c1418609000200142168455200a00ec039900b046225bc1d987e709ce1ebc40085d90d1e19143b587250de256b2039cf270076403c141860900e63d4410c896f0fce1ebca9090110353100c087c489165d01ce02e824b23910006002842d1a1a01cc087800104d206a48048119075e36646ca8677097e402c11e83e90182435c6f540c180520264bcc95dd018112fe686800500e6043c0008269035240241d78d95097e3d4427bc2bf20224aec59744bf8cee18741229910875f04642168461233e401410b83e5075e4c1c80543af805e085c1228f5100ae01d43d887b30fd220442eb83ae835309a4002842d08a6116c8028d991b2a00bc08981a920224aec6f5809901821efc848976d0d8e402a0d4c00508b636642299005216e402cc328ade8003043c0398d0d000a10b40d49009023212fc6cc802901921efc3da84f7201608f41f4800089ef043c00280731a1a06a425f86c720222b548088d0d2012046414b975b1bd604cca818475137512fe68681a92012001423082a3233e40141f284bf082228a225fc2451ea20afc25f901083530014216845308b640146cc802f022603243df90912eda402c0d48f51057e43ea0d4c24523020b8c7bd410f80e63434002842d201e043c6cc80290512044c06487bf0f86219484887b50f5e13dc7bd81a9201211a42ec8553201617f411e950a8aa736641448029000a10b408980c90f861ebc3df87ab0bb2154c7a8822303c5154e12287ea89ef0a2433691812972402a0d4c42d051206a48088c6f18e21b2c805823d2eda4014222845109ee3d441c3c2bb070d13de99493051bd506a6a9082bf2272181c3028f51201640148098245009e580a087d00f00e6043c134990b0c76404493090050c0e3434002842d0352402c11e941f2eda4814a8341a9a0ee091456f410f821e06a436a86d909ee01ca0d4c10f00e60a547bd86d50db22a6c8308072821f403c0398d0d000a10b422a90050c0e06a4087900b047a507ca34976c821f403c087901109ef41dc1228f51097f18ec201c2b31ef506a60028455200a181c0398d0d085a0a547bd866d0352402c409976c835301cc14a8f7b000a0354686810f202206a420182172979100e0398985048a48320d4c0731a1a04348308dea821f11548028607085a54844379091057e5db47a8900b0c62091483b82951ef60adc8bf40739a1a00142168f27005a01cc0878d99283a06a408990050192117422587bf0fc6386c8058a1705723dec6378c7105860e1e19d8ffc821f3c9c117802d085a116c2309009200a183c1f28981075e09a4afe88170f7250848e540739a1a3c9c117802d000a10b4807828312de1f943e080732a923662039c005085a403c793860905063434016822f12de1f9c3d7952120221f9440a8c6f18e201cc8048119218e1a2c85590050cda117c2268f7b0c760cec06a8ffd070e261415d84bf0db101ce0398d0c81bb48347bd4073800a10b48078f270c120a0c016822f12de1f9c3d787e5102a1154802976d20161b2c345866b20210016002810f0aa601cc30e804101ba100c80489e710ce13dc1f089ed200a0fd42e082010122261c4c78d95093e1b5cc8989908b8301cc002810f052e47047bd44f790ce3664201900901ba402c0398005213a29dc80283e314ad100e00280730082043c30e84f70d920804201901089ef13dc03944398402100e1218ade81bb01cc002810f2a4e241413482a3200a36642e0900913da0f848af4073800a043c79380dd2012219c6cc941d0066100c8028905311a402c1f08e1b046251443f287e720221f0440090c5286e01ca201cf270066) (ReplayFast.packedGroup 6 0x4aecafe87e9a7fe365203ac005271a01d46cc802d233e3c9a3d5d38d1b3118a652f86288eaf0a5cbad45e78bba179c35743b1805e0ec239cc5250a6e5392303c11d2ca907160f681c50c0e3e9a323cb61157518a68038d0907ce3ffa2ecc0410405064e301802d2155057e0af81928baf0e9c1d4890e83c718440f144918ebe6132244c6630cc20252205cd3b1b2213a46cb4387844208947ea431f89221e7c1ed93a483c746a40f1410f8cc60c7c12b40738a5e0622002c0050002403c003838700e6043c10b82431a1a102c2a98d990512044c17087f70fea1ed43de93291bd611bc0148113201e0a24bcc8d6307c2191a205c073000a043c12286d0821f0014a9190110da25ed41628dea80e70014244810f00e63c9a087c40b0912001480885d705620b0c1628ffd1bd6043cb1a45d7800a0e1c80882c5101a37aa205c4891e4e00142eb8073842e403c14186090002001c9948deb081601ca2ebc001000e3c9c807828316360ac4002901105860b147fe8deb021e3b5a244cf27201e0a0c30480050912404416284f7986637aa039c0731a19122600080070c6e54046f5951f1a1a08bc039c02d00e5043e08f810e870f3dec00282b9070e4042205c05d24e10e1e57893291bd5066636f95e6821f018c0df962a81bb639c9a4409780126262002c005042e403c7a8809701ba043c6cc8489201617f415e8deb0332102c1c34489a01e36641448001000e085c15e8deb033209441278d0d072a0afc08990110c5619f41bd86c50cca1b2c170900911921fdc802909107ca442a0ccc2b10bb1043e7a88199057a37ac3148f51021e09620ccc199201d100e13482668333085c15e8deb03323c9c2eb8d0d04a63c720ccc209049e066204bc001000e3d448078005042e025c80585fd0806366414482bd163637ac15882ad09120e1e6388c6f1a1a044c014943107c2507c1f4909b213a40242d38445070d100e7a884f70e72100c14a8ce1165d1ce627b8097000a23b412b44898db2122436844f7812e3d44002825908060a5427b4647885a3f4a314c2950bb34aec01c40978002001c8078005042e025c6cc828916360ac41288d0d022617643fb82e08bb300040038f51201e025c6cc8289000a085c58d82b104a23434014811300ae1ed40384097800a3d4415e8deb012e100c5878208812f403c7a88001000e085c793828316360aa42eb8d0d04a6025c7ed45d78c120a0c0008007005a0afc855901102321b2c804440b849a3c72203c1292851082605082952785078eae787a0824b0f9cc3d976c800b00147a8410f85760af47fe8deb06f2489201cc2bf2021001680780050e4a00e480586d90da218a42fe8225057a19146f588610fd2043c2448402821f089431481e31a1900e68078001000e1984651875715ce00e468688bd235e2cba01cc6610eae328c15f90110d96402408c82e10fee1fd43f187ab2122216445990c71e4e401484e842d0bb2078a002d00f000a402c36c86d1044a049410480391b320a24573810f055900e601c89e2841308948078f2705062b9c08782a8824b00148058225201e17f431486d91a1a049410481072d4e134484e9005283e1ce2104c00520161b643148225024a343402b900f0002001c2038d9902260a2417087f70f560822203c047057a37ac6699354824b343480785fd0002001c7938283005a40d457390ab0fce0ac408688011bd6191c929941e800b403c00080070eae00146868125057a37ac8078ca30d9640243158407200a5e7c573900f1e4e0ac48e383e1235d04968078ca315ce1b5420582bd1bd604948d78041056100166518ae700ae0afc80886cb2012046417087f70fc622cc79385d7000a3664669c2950805328e13482890506366483b8f2698730104b014739805e50c2211c7350e72448c2114bf984d203625ecc14323652f5e4ee806f16fd2f262ba98c295bf07fc0fe85df27e121ae2b9886a95ab15cc9764ad18aea4cea53bc15b03911b3e26d86ce94c711348654a5b8ab2608c89398ce93db1ee486e421b93da296c7ea821b1e41297e52f900107d2341a52fc3e307ca342a52dc9ed0452087c7884a578c52180c322944f29e90876aae821d043e08ac669421d9e42342c10e8f4e9457137cb8e4a17a35e12f4b2a49ed9e9e3bcc11a8f4693cf152c9e749bb8b4641424c3d35901b526060be81690a7921c636594bd10e1232684e970f213521c6bcf813290cf1bf4876481390260b5c16989848c0f098494445c18c0e1702432c1210db1209e2d396169027285416a898a8f7f35443a147b18ab21ec40278559270a01043d847b98b7a61723d8d60323d11d8694481c88d1f18cc362460da5ce0402303c1190226364a2ebc62b0c2e19a20d4c1a91a12044465140c984ae18dcb0c40c5818a000c06445c9a61a0ffc93145c19926045c68944bf897e324c0858ca2897f04340898d2488731d0c98c871b0ec2350a211c0950aba45ba1f7d8c9045e086466f43c98c12423445943af87c20f22125c3e723fd06a608c810d1bd1066608f839c8303041c07d409983da41ca039c10d215500161f090910f6a442c9c6900507fe4022000c005013201cc00081810c3a010414b92bb035106068df8f7a800b01ccca58f270496402c1188199201201cc002842d0301092e03986c7013301cc00090110132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3cb6580df02ae075441e843d2b3a076c26793df25fa20fc0cf884111020d944df4881832202e4b18907d175d21060c88bc131ea2eaa0cfc1010e1a269cc03819f15862274c4a8df2907f055c1f8959d27be0d3cc0a815701d2133c06f81d5107e0d944ce483f82ae0fc4ace93df107e0d3c5b0483f82ae03a40ea80df2da20d9454c419f8292067a21ec15701d2155438d923511625f220cfc1010e1a269cc03889d1b79055e1f880e90eca037cb6580072da216dc1a78b1b0aae133c21e8157107e210451484df24c616849de8b5b033e28b438d92352eba58cc4f398090555210626796cb000e2104516923506de2b4c0c8920921e61ad2420c4cf000e2af445e975d0fab0b545444157887a03a426783f12d965b441a7815710fa28a40cf96cb000e27040038bbc833f4ef4b658007156e22f44598af110562b4c5a94157887a133c1f896d1069e05248f888410faa6054429819e81bf03a40ab911102ae09a407496cb07e25b441a78881017a28ccafa8a3114b256740ed84cf0e1a5eb406f89f90d921a246d68fd113e529660c880bd2b3a2c249ef4a3181d2055c0ea8a3314622ab2519c36702ad28c61f88881017a03a40ab81d504d25b2cb6895f52b3a076c26793df0e1a601c97e97ad01be150c24d86c9153e1a246d64881ada222045a883f102ae5b441a7959d099e4f7c0c894c316112206074815703aa5b44552415787e203a413496cb036e001c1b68157221a5f2c0ec911b1159055e1f88007167a0fc41a796d101d209a41b685a5275221f405e81570322486c3b296cb000e16dc5848557099e037c4408ad30202137c8258e2f0f02348469682772ee6348a0abc5a52752055a4fccbcb2c6227e2516c00717a2276a514c8c91103001c44048ed82022b4c698483f87e2001cb688b34904b36fc6ef82f71ba5201664e8c9905ee32821f8c4cf01d20fc4412883f100922c61c7838d24f61b2c3a4483f86ca4444518483d8ed60dac58e4825904a0fc41b28a26904b0fc441e8825131120f63b588ec904b03a4b68834f2d9628e421e89ff146a0c5c1b88ad92bbe29ca21ed7d301d10fc6168898883bb3abc0c9c2b31d3d03a654d80e903262cbc0ee975f1331077641f8193165e46249ef80e903ba2a1437c96d114d62b845308595107a2094553927b093610f451940e9953603a20eec367107d03a60748193107e07744c440e9907e064c597918927be49ec24d8a9d2da25ec451c8b4913fe03a41d6832107e21bac2ca8837107a20ac412937f087a28b2074d6d1032620fc54e8ae1165e49ec24d8a39169227fcbd88a5901d228a435b88b0969344345214a2d86ca28b2514c36514512cbe0ed883e95c320fc0c992fd072643aa519c36514652a768be883e916322c485e94249307224c58d483f953620fa440ca9d1391069e41e8841104a1f5421d8567034d20fe267880593120b5c51a47ab89825ec42aa90eb0cc205ec893466989825fb227bc59b09ed12ee5a48c9683272a6c25d8193099e265227bc3ad0a821be441f84ea8327064c1b381932b3a064c25d93df099e26646448996832712ecb68834f15c2064cc63834f2da212ec57081930cd2646c23787ab09ee61b450844f783b250640a384f68327263c4c1899913160dd438b8193062e265c2d28df109362204898838b13921d7c2b485610aca2014b3588230dd65624b33878695c312ec26796d1131e26644c591f9132e6124ad84669932e61b450744bb8cd2567425d876b0cd2076c9ef870d30b512ee59786692da20d3c65193df06fa076c5e097ad097645f457044bb817258c40c8907d179612ec5dc4ca386ce2a02644c6f12c16162c0ed834f000a43dc1898889227e4a1c638c36f07352d8605c9794953f601c54f937d15ad2cbe33481db27be0df4a214b0f82de45c2578c0b90f9620840cf966f30a1280e7208d588cd30b5c2df834f0cd113de00384f714052bb60038a4489ef152427b48cd800e2cca440c31706ea22044664ae79502001c5d24a7394e6001c5c94a0f957e001c5074ab3821637ea54dc5bf14bf0d3c0814a09800e29024f1d287167911be2cb846e921f0e041a648ed86d22c7202fc05f1301232e49780071195232655c8007141122f64d08007130522ce55980071405222e4e98007131921ee90a846890c303fc5544859af4e3ae41878e7a901b353c0898cc08fef600c4ed47abb0da28023abc007146d1ace172834c8cd3040c51a44f78e9e1c5c43d93b688df166c5a64193800e5f544c140758222045c64440558d66275a002c5970de2150c44540019a1a0014000823d0472402c36390110586413201cc3e10cd100060c9803909ee064c01c8d0d15da043402a8001000e001436486c72012402c1f480750f6e1fe417082b704d211bc7bd41939a1a00143fb90110326041c08981191b32402422d91dd01bd064e3fb90110eae085c6868001000e00143d5819320151fde3ab932900711d5e01c8d0d1bd62bb46f5810d0eae402c10b8001000e0014364900907d22a6c7bd93e51b325e643db87f905c21fd6134846e8eaf00143638aec83270ae47bd975b0eae09a40c98f268f5700e412282492c7900e67a880391ea23434406900b0446015c0008007000a1b24804811907d20af46f587f505c20acc3fb8f7b0f6a4f943d5480d800a1b1c01c47f584d2) (ReplayFast.packedGroup 6 0x4b3c1b4953688fb0084035917d000e140c23e842d0996270223ec47d0be6132c4ea45f3953e22b4685893a8a071e4c02ad17d000e241c02a44cb8b52014426f81cb011e493c2f9447d8b52014426f915325fe05342f989d4804345f40038021167111e625e855b0cc262ec9ec817b1dc5008623c847d0f22008223cc479127d11f63c9917d000e046c69d893288f3008421686972082213469d85ab0f9a45f400397bd163604760a48bae804301ac3c9917d000e04740078021115a054490e406b832e056c8be85bd0b26001c23c847d1262137c2a885030e4e171442688230abe1d7c3a885a9309a106421284270f1e02e4265843b0e0e1bfc1d58501028a05340a7905f069e54dc2fc802501ee0f6c31c928314ae01aa49fc00722fa2cd2281c4df0f2645f4003841f2b2e140a498d17d000e24c43c787f716711e3e8be80070f1e2cd2498c00722fa2cca495c3232d891fde0a4932e8f1f11e423e855f0ebe041c0cb85ab083e475429593d10f1e1a8425b8369275a47bc249455fa2fa001c3c98503920e046a23ecd5108f345f40038d4308f10ee62d4800709960ee44c14479a2fa164c0038479126224ac45684a329ba60f442580e508f911e628181b70f2645f42c98007023a1ba442b89db13a611e44eb45038f2645f40038055126224ac456893f09460f44c1f983d0e9e0dbc072928e8997154428198ed028a0eac968411d823a157c3bf84ca8abf45f400389c90fee44da265c4cb22fa46dc4cd8313000e258c59e44cba2fa001c26589db1392349466044cba2fa001cc1e983f01ca0dbc59e8d090abe2cca08ec11d0efe132a08ec11d0997001c8be89c0823b278c0db811b0ebe065c8be8007023a023c52d815b30ae15740e58c99011e06dc08d917d0b7a001c2d58ae916a6132cada8c4e94b7135c98144cb8cc216ac265975720da296a4f1d17d000e27048be983d01ca266c0038b3325922cda08ec55d02b6072cc2b983d307e258456e8185064e0ce4006811d2b85046e8be80071682046c8be89728237046c8ed917d000e2cf2446c3610f8d015608d917d000e015444689451203215c4ef488d800e45f458780550236215c4ed91db13b9215e0cb815b0396451c85495b7120101568be811b000e2d0402a877f19be272202ad17d000e266c59f917d000e2c8442b805513b5215ec1f836f13c50eee9ca8a2d2659046e2ae917d000e33541dd89451752065c1b09387173a1f1c5c58b4302362e523e3c593220d046e26f800722fa25142ae815b0b7a164c25380eb0b8a212c42b882b0f8e2b0c5c086611912223408d8b8a9587164c25385c5109620ac42680eb09be45f400381970b7a4c9c78a8b8b0ace10642d38bde823702e408d806d15850eee66a917d000e356c6b1899b167e001c8be81970aba056c4848b4316c219841dd4b618e9e001c1b088cd0a8a1e7c5b08b34933745f44cd4d63a2fa001c9c38b3e9ab733546a8c59310a2353e8be8d0899ab45f40038cd51681350e3bf89c099bf45f4003853f0efe4b944ee4cd5800e45f45878cd50396270266acd3b22fa001c4cd89c130ae065cadb815b228e4a0c8778cdf19aa42a48e891af004a05d493983270672570a69dd17d000e2cfc29f92e490a303ac4284d358ab62a7c26485a7076a13fc4a984672d725e148cc488d8992169c1da84ff12a61bf44464d2d8dd6478a692d6812d31348e2578ee29a1746dc392947d0649337e90e814d011e55f40ad81cb19aa15448a3914b19be3a8c64c4d09800e2cda683d48b0561337e01290c9328d334e01183a529de0542660c1492521328ea598eba9943002400a8384993b4ffcb248788993316f461999592c4d322638e924c97a3332c0898d589797149c38f90de97834bdc33196190c42081471b8009177b0854a7e4bb983f217e212fc66d210e097a5d7c35d2cf52eae26f972896eb153c43398b51f392d8682f8b61207d2d9635f86bb247d2d861d5911e96a71a8c26880d510d64d4a5a4c6612d4d2cbe5c89679170d2c3e48b88ae9613548ca9586d095eb39247ed4aa396864f7a52bc551161d285e10f8a56821304ac50b40c1821203023dfc6550f7d254e1d48952953f44d45514a73953e44ea2ebc28914e505862eb816095e30c8cc6e49e78b42279a463c2692235092e11e824a8b93172484e47698ed2231a464d3df1191219e38c886695c3037c7344ad988c2410a3adc75b21e92b0e2c7928a8be763e42f94aa7874e2bd2552c7353165254e6e189528f9f163c3e74aa39b862a8a54fd1351af12a762729380845708aca184a9b807e560a0c6c76903192a6629997e494e734d46ad4a598e3a483a519c42d1f4528c600390b8945b0c8c7034a2981d656ba4fcc5311cb526fe18e96ee92bb081c4ae431b800e0c6a4d3c4a913a514561ba8514933b5ee46b240a582b6029492a493991a2001c49c48b39676001c51f48b181be28fa44eca11000e2b02440c20f1a2d200e78c98a28ac72aec0038a0a8ac315d48e9451590061454841913f0ac61584abc4841aa862af241fcaa116ca28d20f7c1ef03da0fe241ec1ed2782225a3cfc59120b9067e20f819e8e4f12bc2568b748a83293c37a8a0a833f1b040cf879f2ee110f61408e8a87e31c9c77541d584de3e4a0cfc6c12bc21dda0abcd8f05123fc2074c541246d037e1f880e92da2)) (q (ReplayFast.packedGroup 6 0x1a94154419d8dd232d411e8e8682370674317811a8e47262420c89ca899b37fc1128e0887231c8c11784cc833b046c3af831d06ca594435198610ba60e4400690d323860de41908365063a046cb2886a30ba60e44aec819c8723580c683419d82361d7cc3083652ca21a8c2e985a9033a470c1c8831d32c2098449497bf126610644988aa9139524ce4988aa9131124c664e9033282924a6a148c39281506768699081001a341a08dd17d02365a8c0ce48ef8b7e1cba0cec11b03b606723fbc20f2a56589c2ee871d2e851f5e68e8d1109d232ca391ccd70432338a13dc45331e10676190811b0fae0dec2db831d0aae09ec0ce962f009617742f094ad0e464bf42ea8a9c833b0c7408d85b70fae0dec2ab97ad2c1615bc13d89290aea15cc6f791890e1a4f7c1b2818502ba056447792fd0baa1fdc55489f3033a24c23fbc295008e1fdc1a5493193e626344c78f7f132a593c4c8492982da010410185dd0bc21c8c8b797fd0a7909ee18e811b0aae16dc3eb960b0ade589c2c58def2f5a462438693df06f60dbc1b2831325fa1754080827b12524e4c8198aa9056227cc34286cd0b6a26cc4d8958b136924a6386836f030a054cb90893126ea052454a8b0b25f626ca13dc17512520a9c19c827a92632b245124901a3524b8a477cb1901f522b62f082e68fef617c17347d786ca0e6232bc20f041a17a4316c01505cd17ce6d7876d1b650d4e4e8959106ee267a08dd17d0be6046c32b8a3e82370c4c1b2831d0be60c843eb811b15622abc08d862d1559046e0c887f72a862dbc1a9885506ee075c08d884a8fef2dcc5b8835306c2075c76b47d793fe29145218a410a8e4fea3e8c19112da272a397c36102051906a8e954086a7215442788491096420c2c9854706b6190428e929706a64e0a320c54723290d6e1ad89ce8be745f41bd8365297e19041bd92e30e3e1c841b2947322220c7457783992be217ca320c64122221cba3e3cb13004228823c8cb1308322882397c72f16d11e3e1128cb68e5f10645204641a2fa1902374c231045e3312320c6e927be150c18e86410f1e2a4c50f9237162919061bd876506ca4b8c38a85370a4e0c74b2d86e927be51cc1898aef26220e640bd87910e5e190490881fb2f562d12397c72f147d1e4687f93de8f1f106450946e9a2fa0d941bd947322220c74577931107324b8c2f0869f03ae17ce0b8946d1796470cad2800d1a0e580c2f9435386ee0d4a32bc10306c22daa316c547245106767068ed5033a355a2f9c5510fd6620c28291c3029e617c81b45c58a9e07a43f595570a0a15d43829603001a004486996728abf550c5b84503aa862caa265c46527ca119a23ece7b05da39f220cd3df0a7e164c0d085c3109a192c08e8419099611f4b2891f10a7e164c2e1884b22aa1e445e144cba7be14fc2c981a10b862134325811d083259448f880210f222b3a23ec2c70239106608e93df06ce15741908149083221fc8ac847d1a59129e00a95c888fb0044669441990fe39541808e5c823b00849ef81a1029211f408e84a7099657d435886c10831132e0a4853f0b26170c43f884b22aa251a253d80710fd04769ef853f03420474888847d0b260d6a08ec47d004223bc47893df0292068429f85930b8621fc42686eb0aba0c8499687cd316a1d143a1811d0e32195c59495f10bf20d94565447da70e4f7a21dc55d0e8d1066bdb8b5c879f00842c98aaf06b7170c425915516e5084e572885115ad06869ef81a104264f144e6421384264f7c0a4936310fe553c37582f506425e2472a97dd1f49084e010899f0343084c9ef835b02924f149b1887f069e0d7437583cf0ebe2c9c76081a116a21fdc5a343cfa7be4e1c9e28b6e86b7084c9ef814926c621fcaa7830b05ea075c1908eb11cfa59fc7024213a7be0084109862f300e44da109c21306ce64ba109d3df0042655a08dd0830366039489f955b2e921adc786821316b90156c0f8c39030500868be8007023600843eb8055167d07beaf887691771015601080550eca065c8be811b1756001c6a18551111a2cd202ac11b22fa001c01087d7167e056c08d84df0b7a15442c9843b1a9e129c2e2884b105645f42df810700422394072835b08f60f3c29e800703de015423e8d3506fe2cd43e3834f23990d6e1ad8d4f023600843eb8765032e137c8be85bd000e159420c841b0b12169c8ec8b8888fb3c54599435b8b2610ec6a784a70b8a212c415917d0b7e041c01088e501ca046c3eb8765000e07bc0cb855109be01542de8ba5111a2e1c2d38d350b1247d45be4021804245f41ad443b836e046c02a802122fa001c21d97f1138110ee4a189008237046c21d8759032e1e941bf97f111ce174c1b4918b068d10ee02a802122fa001c5d393c51739046e08d917d000e4f1459c411b80aa45f40038b99270e2e9202ac02122fa001c02a97cd128a250c08d875f0dd22e740a4879117161f448f6960f17010ee65d583dd242d0156010917d000e0154bec8b4080ab5f3402a406b945a4e52010c79302b645f42de8593000e065c035855b004211f4083855f0ebe16a4c2684190996140cbc084ad0172212c42683b90f9a208c38186ff08760eac280814520be475c1a785690be657dc316954a8be744fc0568b2f2fb60d22281c19700d6008423e81070abe24fc265c75f153e) (q (ReplayFast.packedGroup 6 0x8146b241cd91221e5a03cc1cd064201e4163834f07390b1e0e683a5116a53bcc8382c711a3106408148b5839a00042818079137a00442f8801f0bc608148be89b704ce1abcb9641cdb20e001c48440798022008c00f8019116a073c0e68939004201e245ac9e303b6000428189bd074a0044011801f00322884a77836727be334c4f788b511a202dcbb24a2193c626f44db89e893df106403c49e98bc600042f886af0a06004410294b493c7278c0ef49e5896e119a4f1c1b709823b6a4ebc55d21c253fa156cd75055a140a4e8c9d11d7a0bd476249d185d20bbc76a49cd92720084c8349bd8022008c00f801901b20004484800700f126de0db84b71db50abe14e926484e70abc139850292cb135cb9845158a2a0dd41c548efaad23a3244dc71723611dce3a786f70a7e163444c889b0c964494424949b273e1dca281c503136e289c4b28007163626f4bb088ee8a07289c0108a97144e001c58d896508325d8459491110a0523be4778a27000e2c6c20c8b24937b2ca43978a26936f289c0038b1b22222592477ca27000e259458d9111144e23bc58e4965939a289c00389b712ca001c59489bd0e1a2cc477749b7936e2c924e6c9b70ed62c7459249b7944e008454b8b27144e001c58d89b71652476c595910f144e001c58d8b27136e2ca48ed8b2b06f6151cbac884d0f9a0d848ec91f3028a164c0c881a50de6213c42484190e2a1c7c396946d0626628490149b7800e2c6c2a3975910960b1c59591550c5e26da4e5c0df21f920d63a790648f3b5cbc41a879c937b076c58d49b5b21609b41438f92833f12dc0cf49b3970a001c53249b183da4f8217ec2fd1d8d266e544800713f9264661881711299260e14c93b8929b31ac64383051895249e60d82bd180523c6010810291bb4f5cb6d429194aa0ddc500428d85220a341458d548523351c1488e88912309b475548899d1a09ac757483384fe0a1c74447ff9a9a09fc6a3479f8e9e1ffa3aac23d19791a6693084d12daa1b6432d93a08ba7137c2d380d32d7916bec748d968abf0cbc78545098a8e1bcc2af44b19ac243947804473860a3bba1d1c5bd0a9e065c4de40b386c606442c885af0e9e27bc46e95e32df21e7c0598889112214242868545227e45742b592d92ea611cc1d188330961157e3a7879e88f31344ca843cf86c21d521cac2b31e99066e0cd826132550d9668b951d324500061b2800086fb169cc41411b8c82252a000c001023662a21b5c0e701d6281a007c5a90d310006000837d079e0004bb093df22223fa42af836b023625341ca97bd0ba6003c1b7858b0dd611e451f88f10d622aac0c88b6d2e921f2c4a88b4e91e31a8c36a86d10cc2136c3b496c52696249a23cd3df08324104425884d0c96514c4788a11140a2b1442884ad08f2281a4a8c14923ad23c68aa8a448e47263c01089e88abf00041be83cf00025d8439144bb8aa21faca41960331050f3e47883cf097607342af45958a861bdc0a494e6879f25440c888f100020df41e789cb16d22db438b915506ee60cc40588370fbe2d6445097bd0f3660ec2e985710b521ac45a786eb30e64f7c2ca8b4492a323c4000837d147d23c6000895111e212ec0e689fe91e300044788951883224ce2d497bc91e30f3c0008989307629148c68a388f7f367c107455f80020df455544bb823655cc00043cf858e00021adc4bb021a044c69843539e9a08ce67182331ded084e218958a80d75a245ea8bce8003046c035893300020d4c08d83cf0f7e2dac2af835302360d941ca836f22fa000420c859309ce219c4c18663001e58641ad88f1135207bc109435b86b615144f2895125be07bc5d849838cce4e5404990490e8614ec27e930e8abf000452143cf80022dac000917d1266290c2af89cf0a8e0f3a4b1c5e90caa1c74bef49478caa5d12498d44d0e910bfe17f8e74868f41cc8608025068e0b944fb4001823601ac000459f810264b2035c0df03b60e72000c0010b3e4444397806a800301ac2cf8353023610642a7866325ee62d4b0c83652ece64e41b7802106c24134000816f048657047a890d3057a4e746f5459f926601ac397893300d610642a88021126222342af83610042167c8ed885523b22ac45aa884b109a15a49b086a50b4e1f340d28aeb16bd24c64e891db139901ae4a6893306a6046c49887bf0236198cc5f92f732720dbcb0c933100d61c5438c8a3f128e46442a28a36928f266446b8a1114c207bc9748a74926328fc1b2800f126626244ff894714890d4e1a9893115ed253608d8379327124c649881db06a625344998af315f2008454395152a8925361a98a1292771d0c4a68c39129524ce1b2893286a70d9449881db06a522062ac8c888b8b1c742ac973e86a70d4c16a89ca86a70d4c49d84190aba24c408d8867316a083c44085c502de053cbce894c86a70d4c0e689308fa3420c1bb919b2e050d4e499893b06a61f445b44353927624cc2af8855109644fc1a9455f955a157c5b7435385aa0d4a4a3c59106ee4a8c8aa918d2a1a4ab4538884b14ce063c4699041154524fec73818892770b544c44933823650023e8cb6d0fa22aaa02ac55d00aa1d0c3a2979f261524c61b2811b1d6524a608e8af28fa31f445b546e982a64af20c5c5250a72062a00ed2312da64822007c01d001e07a40f6844301b6) (ReplayFast.packedGroup 6 0x40c873984e816701e40eb800123fa154431780b3309e060c9c585050c32546c00086190d5e19dc4448502816701e4000972503ae140cc508889065262a203cc1d7000247f42a8862f06422ecc05983c327161a1c4f0946f0a0a620c0ba90370ae615d41a682af00f11a1e0008503071a652a1e1c0b30aa200045d983210c5e140c005814f0786427cafe43c38002140c6538505078601243578677100502ce2a8800117660c84317850301663c046b080a101c2439c02485052c3e2312059c55100022ecc0eb80b30207000428198df01c2257a059c01104260e3468088d30c5e00041a78551176623040eb8503010a053c9a2910f296a040c02485050dd63bac57b86890d0e2a340598b0c91a7230450948d1811a096a465c235043e35aa462c001277121ee008887a918300041668502917f179cbaa45f5800217d245dd577290e2dba45cc0010a060d8c46848b58002507428148af802205d45ec48a7930602849f2863b1eea51721b2c21706c9229681b8f2891370c6459e435186be0d445294831956a001c502447d913620c423e489b9c0638141758dfc9123186493e487f90fe287a08dc217023520ee0ef87dd1d8d0c5651a831514250fee1fd8a9a8fbb077c65147999e060ae479b479781be0d3c4fe8a15144a288c8968a1e8f2b31ac62582eb18c511ce76384731d1901ae06f806a8ea329fc1bb8a0a8e130d3c46846ef98960a045ff46a39b6622946d345fd9f2e38e42748f868bef314c1378bfc8beb352428145f18bfa08aa2f5d7751789178ea1f832724e50d4e4ae835289df0044c5a95f0851b0a3427745d784e2178c17685d68bc70a246b8458d9ae6178c176858c8a7f14fc2f58fa105f63fba2f5c53f060e0bb47e445e39b0609bc7b5459985da360a2c6d56b1c6914fe7388e4305de3942270cd5d0502360a24cc4fb0b5912460008d650a05110e61a8271188510266ae8e2305da255a1d4c39312bd0e7e7998f05073e363417c8d5e874f037c8ab43a5828a55ea135c32304d50dd63518502858f3a3475d82f91ddd084e10982a9821e241a147c9591229084e00388be836f07b40f48443280e140a0d0c2a91e02140a087c1a106ce000428181e903d6084c08781b684d7198c12b41b7924617dc2f2870b036e247a109c0010a060b3447b41b783da07a43798f9704d63ce20d0c0010a0607b40f495fc81b300440f693c080f73ddc1388ff08047529c0fe80470559005e00b807d0046060a03cd75b0261007e0eb8001063a4c740468023003e4f24af59038804700440098ca0803f096cba0825480330d7408140118032008c2d480d9036e16e41d283a909c20e9cb4380110c5e0efc8a889390d62151c00f858f00f2051c2e185511096140489f81630a7a1c5403d856903221e5446b407b836e008c00c9687002218bc49c80d90a8e007c2c780790b86212c841956701ca0e9c1d483bf2e0606cc1b8894480f3004448b80230c5e226a00fc023002218bc89a88ca8023068403c802300f6004400f913501b606dc00c96870bc6084c28182050ea20d9c0ef972c842701e41b48022834301e40118019036e16e41d48335092101e600f85f100f2099c00c8933004501e6008801f004644d406d80790d460ab203cc011003e008c89a80db1b2a140a011c1a100460a3c4a040238342008c03c82c703be084c48442c78342008c4e6421381b2001c37a88b880f301e4109828f800e235203cc213000e0e9c0db83a9077e245c0d080d9003201e446b88b906ea4ab4ac089388427559c07291510d620e9c0db83a9077e245c0d080d91282251446f92c106ee227c3ee86b511890686000801900f20684ac294d2834300640db83a5075227a42d389e481b301e4490407b803216a41d287813105008e00c9687036d006600c81b7098600640db84c12fda3b6a00cc0d900f206dc1d4828f058e01ec00c8941127a24d449786f120ce24b443681a08033001c06c88d500f6244400381b70752008cc398019058e24348338918804706dc36080d900f21ac424c8007058e008c2fa85e30e120e9400c88d7204610241b9821289330b1c03c89690a7e01ec4ad80d912f606dc1d496b5109644fc24c9873129e5634833449980f206dc35886c112fe1d3c3cc407b851e01ec0db83a70eee0b1c14780d90342001c46a88fd11ad01ee03c88d3000e24f2011c0d90b1a16444b5401981b201e40088023003e006446a88d30de201ea163c939051f2304000850301b204744bb836300f225c437793df0bea178c38480110046054410291f1029220ec7108599111e0a3c3b840d980f22244460800701b225c420c893c81b3230400388910bd6126406c893911be251442a81911096420c8aa97030f2e0394ab340d98bd618bc00080110be2007c06c82c69137237c00388b891232f1c0db4847956636ca2f5c8470bd663ec49c45eb89320044011801f0032008446b807b00f200844698547118a4104427884911351266577837f15150b1e13381b707520e9c24c41a1928a23144a080212a86237a03cc0793126247444881b700f2041c00885eb0bc600642ae821512120004317992f06426484c8e89bf065a0cac10282c717560684498992911750b1e00085f10bc6534c35782c69123001cc834797914e001c45744999db64d2c24c86c9058f000428180110bc6)))) (q (q (ReplayFast.packedGroup 6 0x24845ae4b5f8d4a18742688b5f04092d8669882bd1add2d7e2c18573008e2d76027846696b357b476b422b8c020f9c1154b5381be0d3c5c28b9717422e8c27b8b7a96a3361c6a282fb1b652d3eb7d86ae8ba7023409940798b4e53ac262841f288a53b42dc811d00f2174cb744b47a0821be4b3a49e18e2e151cb6f49759c4e385410f8e4e84d309a44ba450384d22782277c4ef0a05008e1348022917f09a445f419b8336140a007c00f0a05256e4ad850288f311e4281469984d21a62258c26909612d16ba58502868f0d1c281415582aa140a0f7c1ef0a05255e4ab8502968740942814b319a0e140a13dc27b0a05000600085028bcf09a42f34b2f84d24bc2595c26917812b7e1348ade812f09a404b4b2984d2546a593c269187907160e28502964b09a45da4b2184d240e2461c26911852c7613498c0963709a4a604b1984d24b3258bc26923311da63b48502878309a41e048a99152140a49bc9370a052c4e8228502900f201c281446d88da140a497c92f0a0524b64968502925324a42814b0f84d2427a16cc2d90a0523864708502961b65842814b0bb2aa140a57cd4350a051d76134875c95ef09a47084af384d23252577c26932652bae134990095cb09a4c894ae184d26452548ca910a052b76134990495af09a4c074acf84d252ea565c26926552b261349740958b09a4c434ac384d24f0a559c26930412ac61348ce0955f09a471b4aad84d262b2555c2692fed2a96a198502954709a46584a9f84d2395a47ec8fd0a052a661349724952f09a48894a9384d25d6a546d7230a0513ce13484f28f4b09a43d24a8b84d24332544c269194d2a1ebde850294e309a4a624a5b84d24e8252bd7bb0a0528fe13493a2945b3bd42814a2784d2411a510c2692805281613493f293ef2b8428149efaca6140a4f6c2692c1927a6134962c8bf317e428149e584d2549a4f1c26920ed2736a8c8502937f09a495d49bd84d242224dbc269294d26c61349404935f502c281499d84d2435a4c2c26921cd18ee134863a92ff09a4847497b84d2428a33fc2690cfd25de134903a85430a8428142a38546140a0fbc1f70a0508161348204854b0a94281429f853e140a1b4c3690a050a5614a850285330a64281429d853a140a06bc0d70a050a6e14d8502852f0a5c28142938526140a131c2630a05033e067850283ff09a40ff420184d208020fec26903f91a5634a85028d4b1a9428146af84d21aba070c26901c10ac6158850285570aac28146ab8d56140a0fcc1f90a051a7e34f850283f707ec28142a7854e140a1b6c26906d9032e065850281a30344281426184c2140a356c6ad0a05035606a850292eb4b349f493930b4e40f20cac195004925c6000987f0a0525864b08285050e36846d684e91a8125ae4d78021130925a604f97fe92c3102c1448e59200613a4806483390663b441418e7e84cf0004afa86b904cd257e33e80b28023004491945d38022174a1d1c0110745003e008800e92b700444d8434780220d1a0f7c01103dd0ee600883b892b300444b0495780223b2207bc01101ed240600889009257004449548578022215a4a7c01116c920f6008883c814b0044052494580222dd20f1c01103c50c7e008831e928300444f641c58022071249ec0112931026600880988f7300443dc476180221d8249cc01112e922a600888a8926f00444fb493580223db2263c011098d22ae00888aa9267004456e492f80225c9a496c01116c512ce00884b28d230044348492980222eda491c0111f3903e600880f89243004490a491f80225dea48ec01123092466008916a922f0044bdc491580225b12488c01122e91976008865c921b00449d7490980222a62483c0112621240e0088aa4870b00441c248fd802257c247bc011243d237e00893aa91af0044c5748d580225f1a469c0112511225600888949183004469c48b980225faa453c0112d19225e00891ce904f0044b61481b80225c2a3c8c0112e751dce00889368ddb0044376476380222d0a343c011257117e600895c48b2f0044aca44d58022430225cc01128cd105e00884168787004499c43a58022488a1c6c01123650abe008910483af00448d441c780221d8a08ec01120e5043e00888968207004483a40b3802217e2012c011004901e600884d10b4e137cb83401f8b2e59f2002c005011a135400f4005802201e400284d1042602cc2a8837b26221a7441386d8800b040cb51862f11820004281810f27be04740e3831306421e441af8004838f075c638800103ae071c08188c10c5e5a8c087811d0e9e4f7c1578791325e0e6c1a783271252287c1d29120855f4f7c94388b90ee6287a08eca25023a2c5a087c10f00f215442688001055e03345d9838d0002533c281438d8022075c03c82af10360c8400088a70022075c03c82af10360e3468080011182140ca8a94ae855f004403c85a71b86154426f84d10c5e075c00085032dc204d403e83c3055e05d45d9916716ce58a4b5c936d218212e40a197f301b22fd41c6834c855f075c03c96e100fa134409a8dc30002140c1578d490022029c48180d8878700442a8807903ae0004281992f064262d41cd8867038e0ca44ce41038c5e230457b407980f202ceb51862f118224a4509407980f202cc08182af83ae00040e3410383ae000428198df12be) (q (ReplayFast.packedGroup 6 0x589a1c8c06700d21a7c1ba83912e7a1c2c63e8a2a872317a410740518c62014410b820e80a3084c31888fd09c600dc15080511e162dbc12482c982f2589a028c3750c621b3401b86a5054a084c3a580f90e760924386976f02e2547c10884fb00a2493c00988a681f318d45b68fbc817f00dc352829b054a02fc24d80f90d8e0b243e1874b072218d631a82eb1b0e07447db46359fca07446c7439186ea47ac9d980010d8e00dc34f829b054a1cec9ad870d09f613d41c880df02ce05c4b788b5f0b7a4a0c0cb994087231cec0008324859300dc1508219045a0e440ba8f4c81f302fc01b86a505420a9407c8f411ada0be41758f5d1e961d2c7aa81d1046705d42da40f9817e00dc34f86a50536086407c81d105663da417c8a3683a3045c019860f086607d485587e5000e1f0406240f9854a36aa05fc0bf0d9a3d6c36386cd0536409c1648f8a817f3d7c14d82b3057e3e243648f8c806f03e401b97cd046500de5d5837503a25cf42f4821301f224a439282330d2a0a6c15082a5000255ec39d8635017e193408380371e060ae479b877f0d8919369988812817f388c71c8d451cde026c0198a171c3638ac3f295e50f8232cc08980be8c6b0d3c47841d181f208cc93985bd17564ecc34f86a50d2a084c06f86fd11fa19340ad807f03a2220431a83db09b61b5a274ca5514a62924527879f149503e61198bab27661a7c352837505360a84152800126da51bc9ad870d0dbe03e40cb85bd0426037c1a783f9069a06fc478957b064a25740bd88570d9a19941ad8a7d0e46264c254888a81f349cc2de957b064a056c2a8934d030a14f40ad821325060c94467808901f20f7a119c2a111de00041508bab276608cc36684e906ea1c34b1b946f0dbe55ec4aec3250aa25fa40b58dcd100b01a4a3144e984661b345d593b30542084c06f800112522d9c0ef855d266204bc2748b728ba7174ca6b81111a25174e40281191a5108ce15080df00022ecc2e98bab27660a841528213000208cc19289290e761cf436b952312ba16d45b9495daa4605b40bd808f026a2dcc8538c4d0a7908ce119951d1a2e2dca119c13318662dcc4ae82331e49174e15082a500022ec45da85d3011a58f25dac0df03be11f25d8cbab27661a541ba829b05420a9400083230e1a15445d880df1767077c4774bb184265bc42e9816b17620e04b1b956d1ea52ec62dd956d1b9a078e36381e2975f23c44094bab85420a3a01bc03705ee3dbc6c38fc50136503c70d4ba98f020a3a5d2cf311cde0c3c8164ba1959a0ad45c2cf031c720c3c7cb41c3a4b20cc419381c290b321645c24887910e16225c2d5511c192dee15a8eae96eb06745b9c39713fb27f40c78a14902f0a8416346418c825e3a3e1c7c323560be47b782c91e891f0e7e682f92061190662482f91909182e36f946e89d319042da40c7806a000430584e9102e1f0c0638697800e1a5c5cb4b7198960ecc63b4b6f98c6312c17c8c8696db0bac7f54b6b88ae48e25b4c6e329912d7e0ef8b5e96cf0a844774b658a4614d40c244398426075c3d0843926b52d8e08e834c96bf5bac7764b5d82e20b1a51bcf8520fe3e3a147c28f1e1e28dc7e74acda0323cac1878e60951f64fc7464a7d9e5e39ac17b8fbc94833cbc814830f1cd528de1878e4693b3354c0858dca934f276425689a6940f34242d8ca4b031e281a288c5b10a2124ce1a793630d2d227e06f8acd031e2e123a3c18f151d14567b782f91f2d0c5660c828117d5063e00389330aba2904521818f2eba0b4c509418f81be0e0c459800704260d3c52283710a2a20d4896938906260c5451e86eb031e198c3a385330e2a1c6438e9191250a248c2a2889f147228dc8ae95a92f022622499c93314830b3c1b44933800e290cb568a4081bb037410a48d18cc60c8c4684921829a009243dcf631dee0be47a2469986d229f233dc5dd12c5074e436858321d106360e5930881e30634559407f8aba24ca02dc4d101e2016c35280d5026601fc02d867a83a32444515407f84a21b6202dc0f109a207a40e981d102be04d409b805b00fd074e0e9887b004222ca03fc4d101e208040f4807f038225fc34c8bc880b7016c490487b859e28d203fc4d1026a033403f4201808e010409940f58c2e1b4a03fc15f00fd03c607780f10d4a2c3c07a85ab040207441b684631b29080607886a501ea118c30e84d116c604e20e6c63d016503c607a85a70402134407885ab10f6073408f96d5055a25fc84d89bf2cc9073626880f101ea16ac100887b0daa26fc0e6487b83d20db4c5281d1287221ea100c0f50b4e2a3484d8ead0cf503d607a82010cf71fac546420181ea19ec006869909a2080430b86d88d33187410086a48cf703d407780f109a207a40128921009e2a344db846881eb03bc07884d103d22d7c07a8025009e21ea07ac1e916be134407a86d30ca2185c33d8421016616142c1825101de03c40068205162606fc5ae46798ca2590207ac4d116be643c5af84d10cf21a640fc80f503d21b1436c89072f3e06fc5894b5d868e1ace14986b28cf713445a198a508c919e607780f10cf619e45ae4b5f8d4a18745af8b63808208125afc0f116be03bc3528693080613443508b6516ba113c5b14b6581de1a94349840309a21a842318b63827207441b68d9496bb16f4a1681e9004a) (ReplayFast.packedGroup 6 0x37c0e3829f0bf2255c5788faa838f00dc2ae83230b3e198c01982130152058e12e82ab011205061308024815307dc19190d3006e15742cf8213004a00040e3826109aa5d74331803302aa0e040b1834d01ca0274054811d05561c740a088a929da0f6c35f849b31e618f40a998750af20e0406f814520de2b5454d820b045e063c3a3880d117908be5278a55140229248c6898a84170d3c52f8b11240e214a0a0c1410201071e10983c327264cfa0b1c1550aba167c109977909aa09841a685790b0602bc14f826b08fa09740b2946282835d742ae859f0426037c000986f011a2344497815316265aec02880e50936058c0e38a5f240e281c0a08ac0838f293c52a8a5314964a8c5004163800e063c45885b1113a05063e7883081bb328c763406785820ad46ec40378002037c0ef808d0aba0c8c331975d11a20974149862100a200dc29c815902c605748ad90d30426198c12e81f709aa00041c08215069a258c33c857308f2505a028c55d0646084c1e198b501b900de00080df0646077c046866304ba07dc987949f27ea0a7c14988d12eba041c2ae82170066084c01b906f02a2259427386fd0c6a18e40f797830e2a1b44994838128c6014c0338050818b0f9c5dd406780020e0464f802900e21ecc3db87bd0ff20b84003818f11621d1c50885b12c260312028cc9f00a200bc03887b310220ec46eb40519a4e0adc6bb403786460234331825d261e1884468855d002a05344b182148067037c00083750066082ca38822f00ce434c0a08051006e144c0ef40378066082c869814104260dd4a3887250dc623f4448854f276600dc15082a51ab23ba47468c31142e18e474f4067845e0dd4019820b0dc6084c34f806728e223f44488391276600dc35282a10b7a084c483854f0dc6037c1a7891301ca434c00d800d0282178c3dc863907b6414c09185b504b223c40e3422f80664fd4105422d864610ea105c0670002014401b803305360a849968ba1206e17a4b0c817101f20854031990c83eb0ad456641c79432287c51287cf1435014603380330cae014205fc55d0e81019e193803280a30a6c7a94037806600dc00082a505361b34363821301be0c9c1988f5318e6085485f813316be00240098760806f00cc14d8631064e3d4a019c69f0d2a084c02881f503ae00cc3638631038e1e82019c1f505420dd405f869f0d2a00cc21c8f0a806707d4150829b0066014405f822d006e1a7c10989192766019c93841f580a207d431b86c7054a0a8401986c90d2a1b1423880370d4a02fc785874b1e6235a47978f2d022e0f8c01a8601041508b62dd85b9188e30d205fc29b000208b439180be845b0144019829b0542084c2718c5311fa18dc62240bf80a200dc15282a10d2a1a9434f8033017e08b414d8798845b084c36386c90c6e24643628d6928223ce479881170bfe08b4123951e845b11c47988cd700520fa41058f2d0e6651d491d420b88660d1205fc31300a200cc01b81450d4a0dd415082a50d0a0d3c375874b0e7a0c4405f96270ff6092444781f50d9210446b48f3119ae3cb43b88f2f07d210cc5d641f580660a6c150879883c327244e983ad13a907460eb9770824f0e047c040f983a20c92077c23312950146019829b05423bdc1598f028067014401b81710066205a05fc2472c4d01461508f0b006703bc05f80370d4a1d2c028860306ea0a6c15281e1006618949b686370e4a191443187e129ea35dc15c8da28067078407780bf006e1a943a5805105360a940fa820f20421b2430180f91f0e369c80d8247013600cc08b8d112156001c09341f585723e1a0f0c0ef017e014430181e106ea0a6c1d081f50fce200410586272176541c39283e726da51bc36d885f0cde33bc7b7951f05d6091c7bb420b817e07d43f2881501de00dc352874b00a20dd4152822f0e4a4db438684e7041e4b6c1d8820b07c608b2117c0bf03ea1f9c40080ef006e1a943a580510c060a9432286490c4a0f9c1f1820f041608b636480f9048e344a105cfcd1a360bac1238ff281df0e44028863f01de53fc1ba82a100a218fc0778257000202fc386869f26b60e4401b86a50e960a6c15280f92c663d4c1c08213069e23c442b881281df00dc15080510c7e03bc0e8c17504b103be02882a500020c9439280ef18a2285c5ff40ef817e0dd401b83910e7a4ecc352829b01be12640b381711ea614f4352829b00020cac196858916e664344fc848b01de19d205fc23100a300dc1ba829b0542000405f805103a2085c10593b3045e0b2478b822d19fd0b261ba82132a3e17a49b6855d09dd08be391873d2c4d082e10b820b045e0be47cf8c5b18b20b22117c21718f231ec117962702ee34520e8c0bf00a2074430582f92059182e05f80511f89082e17583051f85074605f8051006e1a9414d82a50e96082c0e882eb1ed2182c36482b91f8107467f08d891ee207447f386c91fd9182e7dc8d8103a23ec21c8c375042624a4305406786ea084c033805d04ba0e4431c8fd70dbe23f21c8c4f50aba1c32105d3b3017e014401b83750536084c00083910e461e7c0348067041623f436f853d0e7b1cf427a870c8f3f000414d80bf0e464ecc3cf85270a76518a3cfc0bf00a20e441ba821526624db2391c5bd0b7618d62bc857b121d0e469d986350722083231ac5270a66))) (q (ReplayFast.packedGroup 6 0x5b2c33484ef0ad60f5426e84c1096a06c40ea86b11f0622643259263000e0b5cc1c8997131e263498a89c8836312d426e859b0ad60f54003838315ce299c52e82d7132a06c453c835509ed12d62b583d507ba14ac29284c101be07b42d1841f096a2d0c16c84cb0412035c55384d50ec60d0499a963a8b3715acbd88537000e0e0c0ec864c8b1b001c1c1889d2d5a2a0a2b5c4c10a93124c28fc57109e7155c2e644ef87060dc41b9c3731139137626092d303aa14945729952892f210c4a48838835b152438b874f0b66166c26e9315106e44fc2b5851f035a4a1a223c7ff050a1dd221cc0df1ac212c4c3b80491375092e33b86110d5d007e4cb89951332007c4e440f58c3a03d20eac497092a14949dd4125814e2812078c0211429031604e8063004903064d8862114422b1402081d50b325de406085b122821b8406280f1195e2f6c223860081e303142cc85b1228217bcc7184330e4a0754078831314e2085cc528ac51362198c092842d0a0613bc2c68e631cda044c4ce8ea11b7504962198a710cc6031439281d5042e62944d8824b1cc60494736424b886629c433180c50b3216c48a086e101821884bbc8725042e629456289b1049604946068d3d04de111c718424b818a16642d891410dc203043109779158a26c42ff8c0f088d03164d88a71314a075421985990b62638c8a080f105da13cc3928217158a198c125850309de3efc7d981130189092e5388a21008203c418984330cc662940ea85990b62638c8a082ed09e61b842f780c10e4a085c0058ac50c4210b4312826f0c160cd44de899d049610e47b9893089e713cc2d8c433314a26c4aab843903aa03c41898a210082002c5628a710cc6096c4bd85b10b1913ce06086210b325de40ea8a2100822b14c71914119ea2f8464886e104de3394223c33508721622060c59908661c940788a71042e288402080270016629456289b10c4215c45b484f32aae175c2818663085a111c30182ed0182344c6798cf11922190c1378cf7137a3392060c2ed085a189413781130c162a4c9e389c9029218d47d88fb91bb60f940604635824a2eec1f48fae8c4b36040928d7e8c173da40928f668c0729c45108041086626c4c5285d70cc616642b884f30a06111c2168725042e002c56286d7137a17fc30081251c6209bc69e4601995609bc64545ff9c6609bc69f407580ea535c68945d78b3215c431089b1314a2da40ea80f106262b142eb424b9f7e33d47d98fc7049637722ccc1d501e20c4c56289b10f0216644bd85d7947e16322ccc7830ef61e040ea80f1158a26c44bd83130b1a166419a858918be0bb4609459998ba0bb4608443383aa03c45628a21136210ccb0a870d2c3e16646e18a888b330c4c00584030b1913be2cc8d408867037c1a786eb09de0d9c5048b9f07d6294455e8b1d032260bc5cc41d583aa10ca2d8c245137a1b42277c0f1062e037c1a7836705c228d458e8aa1302a2ce2219c0f1158a18844bd85d687d729440108b9e83ab0cbc0788ac513620a240abcd8705da3512078c4ef06da10cc5628a7107d6055c120877b0f06075419781d5065203c480b82bb1ec103c62d880f105122fbc15d8bf68b630a245f841d58a160a240ea450b9af609c46d744ef82ae0e4c5628433091735641448eea82af2b14219815689072fcc1448c6680e714840394479afe254ea219c781086610e65108041001210e45384075a9ae01d221cc7810872169c22b870d06da198cc9894fc88731e045448a8b0bce2ef21f5c57507d61e04219c4f30dbe29c446193310e190fae1f58335158a35cc1c9989087d70fac2ba88c314e22b1419a8d73049e1b4451086210e1e1b7c219857b0b0200241208b250db21314ac997e9312110ce0cb80df03be62421f5ca7106462b1419a8d72878718ac4af4391849a62721a2c00714250a861508ad684d309a4c3b42e19676008451a42c9890660aa12fc33501e1000e345825f10de000c3f1896e854b1e1c8f282a18b521d72135c59110b9069600081a504d60a848ed8b40854300040d2826b004221045d3426b869e29442848a54834b06940008a3504d62cda0d2c0010b2200cc1a786c1146a2cf4150885523b21bccad080e5109a213c2b48b392d8e38a42a887cd224a2cd459981a50ee212a4446843707d6270431f94ca854300040108aa103224c8406f834f167a2ce42a388550de64a5c426884f2502054c28e85511092051439692d706260c640ef8189011a2ba2135c00100422a841a7826b167a151c42a91d90de64a5c425884d109e15949ab851b0a3a20ac89288491e2a127c240872d0e521dc418c8c208537420c42587db105e5254285927884d7000401080ed154108ce1cb879684633eb47ef422f98ae31941758c3a8417607c61c8188838f04a415540fda1a64fd4c1340a9800e063c4ff4037806e0c8c0548159229a04fc07e80dc82c7306460f82eb183903f60548323006e05648a6814d027a4b2cc37906900365d742ae859f0cc600cc310824302c603f40e3914112c61b7c4938a9c838f084c3c1933112121b420b1c0330426058c48a86bb0da1058e00091410dc20e0435940a9806e198c0e3820b01521574191859f0066084c0b1420b842622a42ae83230b3e0a7c4ab826b04ba3904a1480a32c85071e19180370aba167c33180330426) (q (ReplayFast.packedGroup 6 0x2b60ed91892da2175c392800101be02b4b0d86010342231414646018a0657fa056d6d10002037c8c79877054e45248f385a52da202b47bc85d50ef202ac7b945ff8cee187435745d780020c7453845d58cee11022e7c55d316917360838bf88b9307f40ff800d115916de000851f8a3e57f22d9c45b30ed16c658785a380165daa2cdc61908c22da22c6c6cd049515ae8b18661097a15648938043256229ccb884549ab4a4b9a2a1c3ab2535147e3f489b48a37028420144f7815a19d40d044f1ada261da1dfc37531990c7e87485830d8213141df8de10e720c7a14dc41b093e0dc4076829b036a23e428d973289d7084c3c8429189de0a4226ed17d10ad132e32987b086bb0c5c504422b805e08aa1a8c35d06a1130e58d800089730e4455744b5951600ca255c2130971125e08f98aa818b07ac06243c383da0f0a24ac6950ed1066e1b4819a88df359415544418806000221cc75921f23fec44a93190e36482a0e2c00103890e161098384863f0c7c49e442fa8e624da214c00511d10f3eb49930d2682092a153cd95054d0e0e2508df686af133c16cc00713110b3e07686b70f390ac61d2878c8497358415841ef823a10a405941d582de10420d8c1b118820a1c61b41b184fe0a0c63641ad9a1a34743b68d1881e729241b08b8881d32e242558b7e80c319a426082cf01e65b2c0748bc7035a06c40308a4d15722e74c848b9a80c303cc0748a352d9603a45e385bf00c21cbc507406181d22f1cb6580f3036201844ef89dd06ee0f3a030c0e9178e246cb6580f30362075403081ef2d9603cc0748b4083df02e40c8871722aa60cc1bb87cb10421f7c8eb88a1028a4adc3cd94c70aca1ac41d584410d0a1b420eacab514922e245c5985313a906c60d680e901e613040ea81b1170e44545a641d594a2445452641b180c203a40d881ad03de03cc26096cb24c62ae45ce89c916f20e041bb80e7017207520f7c0f309825b2caeb87ab02d205bc0418b9921b2385cafb90590dbe5c7a0d6c1b10aae03a403080f309ce06b40f795d727a60d5c3d5954b02f650ac04185dd160a08444ed8abd170e29449868e170172039c69088cb1a5507be07480f3166a03a407996cb03de227452a89df1702064427841ef81d203cc4e080e901e62a8427380e901e61304b6580e706ee07bc52384ab075a0e046f690152bb20f1a0f7c37701ce064435a87d90f9a25420eac4ab1bda537c6cd41ad81d22f1c07981ad141e294c5c4824b13b906b62a1855701d2018407996cb035a227491b8a54835b07540d6854303dd06b63a787170de2139c237854322aa25b495e88370ace064428d84eb149206b41d5954b148d07563a785b313aa26844c59659032210ba0d8c55701d22f1c07984c12d965ec484285cf0ae207540d889df13ba26844e489db06ee125a0eac53902ba385c24941b1898242140748bc701e65b2c0d881d5149a2ae45ce9853173507560d880e9178e03cc0ea8a0f14a62e24125c1910b2907560d880e901e65b2c0ea8ab51492614c5c541d58362150c26085570b9e15c4bd880e901e65b2c0ea81efab3228020eac6f10a86075452a82910e2e1d3c374849683ab064405c94e714660514125959f1c2e4aca0d8c4c10aae173c2b890852f6203a45e3806101e65b2c5738ba717322af45c38a510e9e064405c96f914662df413095d72c724aca07dc9d90222045c68f40e9898203a2030c4c100c203a60008a3f15c214940ed85d4803f007c344898e80c32f1c26080df00c203ec07480a72bb22cc436384b481d313042a48bc700c203ec06f81b11662002c1589429008a201c07996cb0a4a14e4074866303a903a626080f300c2037c5e380fb0362201c1588b3100920f54005942903de0b643ea80e905aa2c02074c0f300c2037c5e380fb0362201c1ea84c11662002c1589429009207bc16c80e905aa2bea074c0f300c2037c5e380fb0362201c1ea84c11662002c1589429009207bc074881285b326844c589d301d22722125ca4716fa614c5c041ef96fe2e247cc89dd160e2f5c68741d583120c4c31f870d070207bc12581d5167d092e5008abd110a23220f7cba714aa22145ce41d586ee28d472f8b388363130436381d481f7092c21c4061978e03cc26080df2e36018451f89e515c20f741ea909d1596385c24a80750d8e27544ee898b03c21a241b1900280c307bc05380fb00c206c20f7d71b178e03cc26096cb0b7e07bcbcf971b178e03cc26080751342262c0c889dd0fd659dc4f389d326ce27220f7c66504a207bc03a872f13b907be5248a471316535cbc841b1978e07b405380fb2c7201940d893690ca2198c12781ef0aae138c07d80652bb258e430b85b712820664bf1893e83635764bce40f389ba0e0c0d884c10cd2029c16c84c301f6019496284032bb203cc06f8b310b920b5c26544dd870652240d844cb800e13046d4898e870706c405384c10cd2130c07d8065258a100cb669639052e0e0c25ac51f1cf10e0e00383830d8e096440942d981e606c405384c10b46107c16c8b0f249103ce26080f3059f168c27940f3898206c433480a721aa047c91280f301a2011451f91fb15c103ce26081b10cd2029c86a811f210a463cbd880f30d4e489406f80d90aae05640c2897d0e1a4f9a0d8c2cf09ba19a400396cb0b3606c42c68a848363) (ReplayFast.packedGroup 6 0x1ae9ef806b0df21bdc20c8a808c7318e46c282ed1b1918e618382fb1af918d61278a968c5f16242af830f1829189606f8abb157a28049e288c88c07029c04e846e8bfb0094055c0ab19cd17d69b18b9e8bcf06bc4cc45d399060a0c625437982622aa41cc818f06f1173e7468edf2d4a332cb738ee88b6f2c0c0038a1e8b471d7c12fc329065e097a2aac55d0aa915fe33e895b12222d5a2aac323128d148657c86ad15a900b60168c3f29f1143e0f481ed03411436c5a80b28a1341543d1867103ad0b3e1bb82ce8a07167405c916d225605144108cfc8907224c24144b3808e2cba241c98b017629221a2c34501e100be9cc8d1d204600bc8164481800e28ea145c28b17f911d618d889b15d1119e0ef80f181e22c0a209c7272a7d103e38b94d4881b3bf479843e78426037c4d383e70ec61c9c44f43e79c8a12bc5bb427d96a209f481783d39f960bec73943cf9ede38e417d8f96873306bc4ef4379835e26aa11fc0df06f108a6114823f19990dee887871f0002037c3b2837b2bea0f3c33e84030732006c47543cf81be0dec3b2910f0e3e36da1ced79f081d07862dd876516b50756417848081e70f9c1aa8ad281d344441ce80f301d25b44b65871b0aaa037cbe684cf079e22f408082e303c2134c922866110321d2c0ea41e193924c7c4458de703c20eb4003898e873b084c259839c879f037c07997cd2d96133c08080e9117a0b8c6dc89c902922622171cad3000e2b1a079d11101e6001c0748555042610e41b084cf13b903ce0798555042610e452140f3a2220d5451a40e985ae5f34074876b079e041cb6896cb0e36155406f85bb0eca5f2408086bd0d7203cc36386c929ca496c99192a124f65de443b8575266205c40bd97e92b260d2cc2a82e30ba503ce08396cb22222b4c08080e90ed61c6c1e785552da20e7498f80df07a610341048deb1bea34c46fc843701e510361e98107246a5b4406f824b01420ce4819943a87a7037c0d0871b01be4cc41569649297a496a074c3cf2da25b2c38d85552f9a084c3b284392222283c0748a5317262e240c892e0879f1c6c92291a70ae64c6435e86b91032445c33084d301be4cc40b8817b08221fac30f887728750e76b68871b0b425914bf182130d210b664cf818f138106be0d7826b06ce273a135c2d9138106be16c89c113121d3c1ce83d313921544010834f0002267c0c896f9138a09ac3ec884d11325d64ba9850f0a1a15140d792d9138611d435891b5138d0e7606f879306f3297c4c941418cfa1b42063c3210b9e2cac00040af8afe15bc310839c80e701cc26f930d015e629414f857d0ade2d12057d73709be01cc98680c70afa15bc5a2857f018e160405740c7b14a01ca057c295069501ce039910306f201040578a2113da0e4424183cf05122f9c1838bfa815f07a40398379008214ac290979f081a05041498c53291a037c00091030b0215fc2be84e309ca020c01280af018e5534c8c40c781be00cc063440fa3421d220a0c379008205040499620828301cc1bc804103d21394156808302810de61bc85210a56104c30b840f220601cc23343798a4214ac20784130d9a1484295841306f201cc15684e30c2e193c4ad43798a4214ac2098617081e440c03981e90a0600cc14983788a07185c233c52f040a2a5c84b906a879f120c608830718fd0de6365864f2a69031e5f48c27184a10dc0634073a7d2011c295852106f2104ca25807286f3024c1bc439d8f1a5de21bcc52b0a425e7c206812b06f261dcb8d8c5303d24f8c14f9649073a0f3c1868c00879f0adc602439d856e301a063c4df17d230946158c090136031a1bcc4c90afa14ac2b7852108ca119c207840d13ca0a8a0abc1130455038e0ab800101c6530c000815701c6180c06f85f506f20d9c1ce838f07260d3c10985a30c3a182c48389eb0a122912071c0e3079e000440183790c060e3c07181570c5e000428185b728de179c109861d040a27a4c52811d0c4a52149ef826f0bf918960068575323116de1bc80e3079e00042db83931006182e4db80c125ed17d65e68a650176264a0abc379079e180c1c98d8f0b4600042fa8603040a00341b385032e120f3c17381568c07000407183cf1b2917d630e85a381c60f3c4018000873b0e744d18a6881c719dc1bc83cf0002168c1c9836701c61abc30e84468b47180c2d185d48abf31246258588888f157ca0e444190ea04fc783437986f219dc00084410d5e186430e8447065e0b1a17ccd571a8e0be46a5444786f219dc00084410d5e18741e7844688830de433b844106ce002c34d85f50c070f3c45a45f5840a00021bcc379079e17d21bcc3cf000227b4020837930fe04e457584c52a750de60008603000227b4006861d0a061abc3398379032e6462301c62f30fd0f3e9f2800127fe57f41e780328c031cfcaa945d78c3251bc9ad90d10a0516be06f8a5f0ea10f9ea9c89f1135100be1f3976d005e623a1e7c00530ed0e764d180bb132d0e6682a87a3137a14b43b740ad947e0cea00fc1db01be0e7400285d703b6462405692fd2da2037c1cc83cf06de16bc4e5801e8b5f02b48ce401f800261dc9ef83130e4a007c2d789f5134627cc6d245af8de20d8c42185ae803f007c4cb45d7ada20004083987703b646249ef80ad063a4bf406f86f7079e359c54c89b712c1))))) (q (q (q (ReplayFast.packedGroup 6 0x84c44a804b2ac200c40d3839912b2049a025c2130aba225405e836d052600dc3f590af00661d0c36c804b06fa134425b8399034e05c40ba862531ce21820d3c3cf16a2044c0f2817b19f6347417d8cb2809702f41b68033311600dc05f87430426157444a82930fd642bc02583cf16a2069c0bd81e59dbe079477541a7817a0db42ae8037042622543a180bf3116012c3f5850500661b4435883130db242bc06f8753268a069c1cc84db29120d6a0d3c21301be256426281a716a613a4503887d0f8a23320d3c0df069e063c06383b1228a2322025c36d00661b44857962f009605c40ba85df2f5607bc0d3839883df1b6406f810709b6522455441a7ac961a3a063c18f06e502f605e82130aba10e48f480370ebe0da446d91ed018e23dc3ad82e5065e0c9ca57880330ee1d7403f82cd2a29031e3af91ed0426236c1b480bd0aba10e41b380c730ee1d7457b88f500fe0a3c1938acd01130a4404485ea818f0da4a5a80bd806e42bc1b489b70b922a6413e8adf079d022643e8bd30112001c05e84a916720d3c0a483ad034e13b2044c00701be2aec5cb889f03220524bd08a3080a302a451a40378aba0c8c01b80510e8644040c482511e5101460638037266214ec28987190a660eec331933f0aaa0c8c10980df03be235c0288369032e02240aa89108113084c06f8925092a248c26d40518cc60c8c1b6859900a2095a01bc55506464cc401b8089265a1cd412e804b03dd022601b93310aaa022499681ef8a6614b410987350e061e0c157878102a204f4c5b4037a6621c6481b85330a5a15541918213006e05bc044808109aa190c39a96192282188427d81ef0b3d190e191874304a23c2a01bc037265918f61cc81bf06b500de191933126161c6c38c85370a6614b429d85550aba084c06f873523460974b848829228226c431084fd09f6000414f8037122204743a98197031a0e8c83686832ada0e6426d80748c731bfc38380b28c4f288c0108b148c4b0df49c9459f829e15442cf460589aa2d8a2fac13115520b62271c36d0525000e304866d000508fe54a818f160d08d6025846e835f0d3c11f81af168e27ea0e6c52b09c60732114c227046a08a22edc0df11c9158e5118a1d106a289229fc96b1436242c51144ff81be0b821f5ca2f04b10e2e003907107162024b72915d14d65d3c27f8a608763001c50f8a0b05be072c4c9424581be0064122818f0ac6283444e929f119109161228a5080330d3c003801907620fac31243f787ee100a27ad883302510c6c41897c87ef2c749c9420b8aba056c10543e786d2005a1d9d4a5027a40cc9d88f228573037c18d80f0802f0fdc01982b91e160cbc00b897d0555005e06f8001002e0ae47858327065e25341fb8033069e40dc1f383b311e20d747bb83fb856a3f7a1f3c6e509be04fc10982ab019617e42a8838d07cd0ece0ef84728573005c1fb861321c65de49ad870d26da47ac850870b09f613d415c414f829e248215cc79509ce0fdc01980010426037c1a783fb30e2085c05582b906ba23c40a7814d0fba00941c6815d11e50ae60198f1f1fe23f941d9842d2b7e10c481991291fd63ddc365812105710fee1fb800107c2199423a953d0a7e0fec1a9453f9e3e4b6c7f2401787ee1d9424380330002084c29f86132ef2587c8f589070e160744973832906561b2c00b82aa8a7f0fdc3b28f0b090f04fc19395a50f450fde7948613006655ec850878314ad0f7ec0589c080cb01941fb848707bd045608a87ea8a174fdc9a243998bce001c1cc44078c0603fa1f5c93303222372122c0df149a091452a43b194a20ec45cc40aba07a02aa1c8c5bd07d502ae05582aa85730adc15c8de2802f1c343b285bb06da084c2a889a50722032c06a85f9002e101c1f3c15d218610d412a987087231c342a88213176a0e4405484fb1382162481e83bd12a60f9a00bc213002e17e221ac8050a790fae06f81df185a30641828c1e86bb0d7451a4245a53e293a08ac6672135030e06f8a4f034a294a038c0df173e06945734031853e00cc149979f07d614fc716809b0cda5d1c3f787f10fe61fb484887b50f821ebc0188071195a394c01481130d1a030c725842d086a04547264071806614fc1498e2d0cda0a7c1f5809b2f3e01c4177868d1c7e1fac1228e2480e323ec0148113018610b421a843711fe04547324031852638b414f83eb013600cc29f979f211600c4285830705da33e47da823902261fac038824500ae3d0a285c29f07d600c4019853f052638b404d979f0a1623ec7f18113018610b421a811511fd142e17d8f9b0fd609141598f3e8a0714fc14483eb8c7222da1d8c00701be0d3c1f585f515790e860108a128723037c0ef8eb485831b0c0ef41fd81be0d3c054883f1675079ea5a81570a1636bc0f382871b6236644df83291a620b046ce415785120a14137900f1f260304817815700960cbc1e9415785120a1480798a5203e0304817826f1f2608140fe8617065e40ac7e582ef1fe20e441208d1902ae3d820f3d4b50a1636bc33582871b320304c528db31b4e18141d0863d042e140c1028617065e36ac6c3862703ce0bbc36e8d8f108a176c12686f7101e0ec464b45038096140a31eca990a070cbc5a844098942140a140c28108111386050800516310a0614082831b160bac270441986fa) (q (ReplayFast.packedGroup 6 0xcc01886eb006e00741939235004e08cc869800d2c06006c19783332e6e0cc462680358556261c36c4027a2fa00dcbe6827d003a00c40e581c2803b00c40138621006e07fc01982931872607c3f590af003a00fc190855d06d200d402881e502b65f3431e818480a30d340cb81e4806b15cc3709562804f00c401f873b064200dc01a802700a205d45ba4051806a23ba013c01d007e0c840134035807e0c8406f801d03be009e01b834f2f9a2eba00ec55d042602244ac8051020e00c401f873b06421bac01b807d003a42bc3f5862103fe580c1498009041a009c1198c8f017e0acc01980351ead02fe0a18225044633b2013c0370062580c004820d004e18840ff80332ef20a4c3f590af020e1cec39b85bb2ee20214bf480bf04021214ac983e116c2058c01a8f9319de3e4411e947682c740747ab901f0be234420a1ccd9047a3cea05fd771091e11e2042d7710262592c23c401d807e0c842ae82130112256400e80310dd600dc028823300fa1cecb1b87f70b690076028803f00fa1574109808912b2157401b989f00621cec2da923506de00c4190803704260d3c11f899b13fa063c0c8801d0d222c0203ec21301120144018803f064200dc61c808500fa13540a188af06da00cc2fc826108dd0226028803f0062051439b8321011248d4973836f03f90226190836d006200dcc0f873b01120c8401886eb006e08cc0ba8171303e1cec2ae8bdd0fee5c82044c033307e60f4194805590ca11ba028c21300623fec01f870306421bac01b855d06d229c4044895900aa07cc05f8051000e052459c40bf87020c4c06f834f062238643fe80c7146a191c3e9841d15410226018803706d229c439d870331ce08340778055842600c419080371ff60d3c5b988f1142500fe018821300aa3fec01f80550e3653fc10980310c26237c19597710eca16ec002803701be0db4bbc8033063e2a4434886b90b5a12342c48871015610aa02ac03f000a00c437580370f7e022402a8163017a02fc10585730aea243a0b1c369000a0a4c194983f1a2e08ca05fc05501120da401b803f000a00c42ae80bd0416188425d83811f0224c205ec033055501560448369006e00fc02a800500621bac2ae821301be592414c80d1019603542fc879509aa13940ac89a514b224942d680bd0c26046c119818d307a1dfc30340bd89aa0014302877307021dfc2154089807e001401880370aba29c41b687030f061e0438086fb011202fc0b1993d27d24e4c05e41638426260c2d182650a5e13949f4838d031102fe018803714e21e52044c031007e00141b686fb0e021e043c18703006e29c42ae8213316a247405f8335065228fc132983f103a058c4558a9f01122f8a0b1c36d0a5a08bc044d117011102fe01b803f000a00c4538836d0f0211ba05ec55d04262614a528159027a296449a405580621bac01b855d042600542cb800502ba01f40c4906f31ce53bc11980092c061efc1a9403f806e02fc01f8031000229c402a86eb02c655ea01fc031006e02fc0008a71007e1574c5a82130dfa1c14059811d02ca07bc0c4815d017907be26f800109f607bc132825f16322fb20f7c46f1df2387c56782eb0885059648b80e2817b084c2ae98b5007e0624294811d0a6a00c401b80bf000229c437e8939162e02f20b1c1450002037c9ef87090bce0b6c43f40bf8aba62d401b820f006200dc06f855d007e6114c0f80df017e20ea05ec0e3050100fe02a803f06ce0da44638398807f00dc0188c392af61574c5a80372a3e00c461c80550dd6084c06f816502de00fca4f80bd0cc2445cbe2893b0a66240c25e84c909325dcc0b1917d250612d4203416392e208ca05ec03f293e05bc0b2855d316a00dca8f8031187201543758213094e38f404a815100b21c1427d9283023a058c211893b0466000458c825f1a91015601880370aba084c06f871b1ff64c8c46a88b90d82444497382d903be040402a847d017a326a05fc353068902f601f8165006200dc2dd871b29fe184cbbc8422806300c4000803706421d0c54b97890e3222940008743152e3c2a018c0bf017a00c40d3cb5d1e1502fe05e8031051d02f601880bd006e15741978327246a069c05f98890e3a4fdc00a821103de0b7cc1f836d00662b340638ae90592071c54742dfa7ee037c1a784a70a16077c4788a1305930b7c5d241ef806e069c05f871d0aba622400a82110e864fdc19380310592037c5d281ef21de05ec1a282df881a4e64187823719650b2601b81a7017e1c742ae9889002a08449fb8327246a00c4c1f808f174a2b3490880c715d107be06f81df151d069e1978327006e3e02018c0bd00625cdc1b68293006e1fac85780330aba069c08381ef2f3e5e741ad800d05ce17a438c87450cc207942de815b0c02019485386d484fb0d3c5d741ef806e1fac2ae8031017e4fdc28281a7020e02f4193923506da0a4c8578033069e079447884ff11620b7c2b141e581be077cc9b41a7817a00c419392352e6e0ccc198836d006e1fac85780330aba037c1cc96d5034e02fcc4486d10db214cc9fb801b0592221a0d3c32706da0a4c7c04035806a049e1598f60809700cc1e78b5100960f4c01a8e6705f63eda01ac03501365e9421b94aa8097026c019902f204639d459197a4806302f41b68293006e1fac85780330aba) (ReplayFast.packedGroup 6 0x38e47b7836d0666225cb3f40278246009c00b8d7b032601041598d6f0486580c6d9806b0191064e01381231b1e35a41818d4500d705bc6ac40518246009c00b8213000201445ff8d8f00d635a4248830505d6038c6d982750f020cc4a388945112101ae02880010082050a028c001007a014456293ff097262940b18193158661dc3128a2706ce01aa0c9c05100024ffc00b812907e1058e00b8f9704e240ba028c051031a0002028c12301c6118c230805101133ca42188f0a80a3038c22d80010246084c30c93b30f021a4c02880890f2a3a3c0b182691632161cb5c89452725058e094839a8247048cb5f816300020e4c0b2418d802e63f4a9698fe82cb005c4444163803a0c940bd8017048e0772091c02702f6356205ec017100602f2038c00105720c6c18c8070811351c40d1927c80a30224abd81a328e1009e01380b1002e200c028411b803a0c92028c0270162005c05e402782460104013820300a21774a8f819280a3009c0588041028600041a7817b00a2046a091c0170082009cb018f9701623abc0b7817b1c720c1c08d4027816201040a180332f3e005c126811b0246314c62a8eaf02de38e418382ed1f2e3dbc3718331004e058c36c402782de00740be809302ca4204013961482cb00740be90810b4e14020b1d4f308021144222909b0b1200743bd946c828727b40f34123856609bc1218017056e3d4c6ea8e9f0002037c0df812303bd046e00b8f7704de00cc15580410236080c2ee82b32a3e3d3208dc24307290326b478d44818f09342ec40bf879e09bc5a840698f024ecc2eb40658fae044c35140278b5245c200bc02706d20ca4013801d065e0a4c05f80172d1601940ad80c8802f0ca40138001003a050c386855126da02fca238017064a01a40638253042e0cd419789a509be139c130829300660a64109817120de053c87783792ed2320c5ff8b71086e31da032c329004e000400e81430e1a15449b680bf288e01a406384df065e0a4c019968b2c6e14f4064929d0852415c03286d4819300043a385af034a2cfa034c329004e000400e81430e1a15449b680bf288e005c19284df04c20cd419782930532084c12382150012057403180690ec20de429e81712c6d031e0138001003a050c386855126da02fca238017064a0a4c07c8dcd018d005e013800102860ca400e870d09be4db41978293002e08c43ca961908ea54f415d8f4c817f009c000814306520074386855109be0a4c06f92e320aa47ac05f80c9023616dc1d08b72818f009c197829311dd02fe013800102860ca400e870d25c61c7c149829909be14ec8f58551018e561c2c5946d04c6084c480861f1a660cbc05f83250cbe085c18985fb0e2a4db4375803301be235ca6c849b020e10a4054807121564fe479a8f2d086e26ca0abcc870abe0c3c60b402782c6009c54581630182055ca5a4163804e050a0abc0270286055c00e94411305055e26f81630e0e1bfc3c1815728b6148c2d14157814203840ab8bf882c7009c1b64157ae260f0c9a14027804e4f94013818d02ca055c1a7832f034e071c060816300d639d4a2b82ed1f9d071e0ab8165065e55ea0d3c027065e182cabd41a38426069a0b2c1a3003a05920d3c8670a9e14320d1c027031b1e143c0917282cb009c0c689e90dde05920c6c02713d2055c386844682af009c1c9815713d206341908367065e1c34035843d05f10636013815713d20e4c18a8165804e038c2d384df066e19dc5594157863a055a0b1c02701c60304c40976a82af0cbc01389b7072623ba013c01d004e10cca5a802706ce587c4c14027804e0cbc0ab83a9073d055e013832f09c238ec1c98858804f050c00080270c6a1b444df8143004e0e4c000816315ba055a0b1c143063a009a0abc0010412122a013c14300020cbc194839b004e140c5648a990da21fd48d14027804e08220a4d34525c5050e0a18293029225dc1fb836c8293050c14985b102ae050c19b832f02c605248f293ff16a1058e27181428293050c19786a716a1050e1978141834e0a3a07ec67d1201031e2dd817102ea03e4917956d0be902fe6c38d6905ee3512044d57b24fa3ca203ecc6118920bdc60a40518626014400e847480a33f6c23a8fdb00a2404cbc482ef060e1c647d490371cb901460288f272c06607c00689b880a30bac18181a31f5100fe0a082ac803f076c00f8001042600fc590820503fe002c006890c807f00fc06f81db00020a3400284f1000100de06f85a50561007e02880df006e188430e878900020f0400296d1003e076c00098a52c6a2a6458d93df13d6102cbb2835f1501014606f80370c42187400098a5078217842ef82130cba130c9ef8a9912c100de01b803f9bde038a01bc5df0002037c01b851b1e0100de00080df1ac100c67fa830d1ca9009e9ff8e01076d0076013801d006200dc9fa90d3065e0c9c00692352c0600fc381878106ce0da406f846f1dfe31a457b80c7085a28d40a48696807f00c401b801d21a60034b018159065e4fd42ae803f000a0db401980510e7601f40c28aa50db101f61b68033076e0aaa028d0d302b24fd42ae80fd038e062201fc031003a434c0ac800d002a4fd42ae803f0e7612240c4403f806200dc00e90d3001a580c19786e3042600fc0009763155a1c740b2846e807f007401b865706da))) (q (ReplayFast.packedGroup 6 0xc00b821301be314c7bb816702f21374c1f983d2ada1c34193832d1e7a0afc28a8f951e06016c2464029806a00641b485bd0066000c0838213056e00a4034816702f21374c1f983d00a21c3419384e52ada0acc6b7829f10f501a600c800106ba37940348d8e8053026c01487bb2f4901a6001801900660a7c09083e70db1019e01a8067000500460018035039600641098369307a178c193870d002207dc14740678396383a028c017294a08d40a84045806a0d3c01ec8f1006a5fc40014035803a00640008035007a02a4500403d8032000401a818f06d2030a01ac0190002037c0038b3b000e00640d2800106d225ca00cc0450032019c4f480bc803300d401e8327003a0cc4022805106da1d7c00180170426019c3c287810bee54a440194af2532050c30e85070016142433a877f00320a42033c04503cd00f6022803506da079c3c0803c808b019c0228069158a01ac038816304e20f4a038c06900a2296c2f08af705cd01ae0228069158a014452d85e115ee005c17383ce80d3019c0c6404580ce0144577803506da1d7c00b821327d20114150875d09aa15b42bb8c551906230c13b855e80cf014401a836d27fe1e0403389911a09019e01a836d0f024ffc001801717520c9c5668069023e019a034c03506da4ffc3c08a8e80a300d41b6875f0b56014403493ff089e1e040358ba90662055c868862f190901ae028806908c200d41b6878127fe000c06985ab0ebe4fa421884f516de4342034c051006a0db43af91e5158a0632028c03506da005c02886a11ac901961be815080a3000c01a836d314a41e43af8027002e079c2fb95290b32050c4f4803d06622dac099805b2a7500f600b80be806b0014001c027002e084c0018035007a00041c783671006050c0f380c1314a27a430e868501c6241cc4093df00ca06ba01ec0510732000c013835b006a037c0ef81bf069e01444788399003a000c1ae803d004e005c034811b04823d4a034cd8f0226340a028c03501be077c0ad8027002e084c3b2803d00a2176c1fc92e711ce121c29395a50312005400d811b0d5207e40eb40518f4a0db201ec003017900d600180271ab2332c01a8113073248bc16c4035802e61f4000400380d210b40288035007a000c00e8027185e30c40359345030647ec477831303864964193853d02921544386824506d101ae74680271996005c757806b00665a940388eea80d730c400b807b07e101a60288035007a000c00e802730ee0da438684e700d223bc035874b26b6184c2e7406b803a1c342a88035007a000c06f8c3111de12645ad406980a246948694051806a00f4001801700a20c9c5bd8ed880a300d401e8003058d00f614f8ac527fe0db4c3b875f23c9000e034842d007a00cc01a80df03be0074013801700a205c41f3992304ba0ae47bb8f1f00063fc2028c035007a01a4067805101be077ca88801d00d6137c2d38955229e11341b481972d721622034c051007a0074034806b86d21c32034d1a500a200d406f81df002e01a486983f880d300d406f81df00d215448d2985500a200f400b839900d602740dd81bf077a15cc869834c80d70d3c478802702b615440c48313003a037c044836f00d6299c528907114f502262a8803302b6005c109810f14ee15d4236406b869e23c406f836f00d6293c5328a7f2b621a62035c34f11e2009c0ad81890626151c37590d30ba2209439681110b8d01a68d2985500a200f401a80df03be056c00e802704260d3c022817302e2125ca5283e73246043c27d825d12d616dc07887c706de078415c90712e2a2d52028c03d006a037c0ef815b003a009c109834f00a261548d2806b294a01140b8849720660f9cc918069021e571c12e896b0b6e03c43e3836f05720e2a035c06b1e5205fc1478051007a00d406f81df02b600741988369064e0724a488505117501ae00b8b85006a037c0ef82b71bf606fc0fa4051807a00cc01a80df03be544400e8017085a01440cb806902e205fc1478b8522ce0ccc08d82170c824d64520806b023227cc79c902f00e319b41e4406b804e335c659830f1a3901a601380df07ce648c12e80710c4e5f843e3405186d200f601a836d30ee1d7c8f680352a22037c0ef8197003a01a40c64035803a005c109800130ee025c01a838f07260d9c028818d007a118c230869d008a0224850936d0c090146000801d158a4ffcc52841902c500f60c68f292af6118c2cd40358002005c1f893ff02c9009e0c9816f00d6048c23980c900d6048c00e83e703460144013819302de4fa4019803d002e037c052883b18620cc44be833309f602ac01a40a5804e064c0b780a5013a25a2052c19302de084c0bb8123014a0cac013819302de084c00e81a327d25ffc02c814f0e1a1dec1d941a3804e064c0b780c900d600f409180cb070a037609f80dc832701ac091957b0326048c00b8f77064e0fea0c9c06b024655ec00b81931e060c9c77d41938606005c71c806b024655ec19382b51cc10326035818d00d6009c064812902c90326035802700a2048c064836d00f61e041c840c980d6014409184b51e5101ee1b6877d04d101ae0138123002e0a7c9ff807b00d6009c14f93ff158a058c18382ef00a239cc7e5836d06660a92035c027053e4ffc5628163060e0bbc52d85df0bba014400b821304e2) (q (ReplayFast.packedGroup 6 0x1a44be4911d0b7600b4364889102ca0c8c3fb881300d2034c00386a5044a2bf2042c3230426157421c80e9223a5f3491a869105b203cc2dd87f70e7602140b5817b01de16d415b40efaf924474109855d08721c6c2dd98d50fd6188400489652ef2564c29e408581d2084c2ae8439223a5f3491a869105b203cc38d80ef31aa59241ce808481df084c2ae8439246a1a4416c85bb0fee23bc07782b681e700040ef80f285b30ce4c71889103410b260ef814281e7000408080f31b8e0bcc1788db5303e370210fc2c905e20c2410f946b27ea3822164ce7705e20c2474893f51bfd0aee0008b3a8573000459f42b780020e5c509415d82ba42c2091c00106a103f600088b2800b239c1bf80fd02150006002800080b703040a240018246000403581230002051409193e500b600020a2c2b7028a030a15bc2872c4508260f68802824f467c1f84123824e082409193ff024d000e0018628807f000c01f40af800602ba15ac00307110ac6001850e843b000c10e42ad800611020d8c00303610aae00185208437000c10d42a780061632152c0030ad506b600181ac8543000c27b41a9800606a2092c00302490a7e0018ada8533000c4d74293800627ba146c0031459008e00180228507000c4e841b7800606da007c003001d0a0600184b084fb000c1a3427b800609ea13bc003129d09d60018af484e7000c1c3427180061702137c003097d02d600180b484d3000c217426780063652132c00311c1097e0018b0c8497000cc95424580062aaa121c0032bf108fe00182ac846f000c9994235800655fa119c0032f6508c6001943a845f000c89e422980064b72113c0031d7d08560019472841f000caf7420780064ff2102c00313990806001953283ff000c9df41fd80060a9a0fac0032385040e001810283df000c7a741e580061e2a0f0c003200907760018eca83b7000c3c641a1800606820e6c0031ff107260018e5c838f000c63741c38006308a0dfc003069106be0018fd4834f000c7ec41a58006324a0d1c0031d29064e0018f46831f000c65f418d80060d2a0bfc0031ef505e60018dc882ef000c6cc4165800640220b1c0032015055e001901282ab000c7d44149800637aa093c0030002049c4f6800b0baa147a0a2c28300f5050e0018ed6824f079c0004123800626d40004121800663646cc411b80063b32085c00330390426001972a81e3000c89d40df80061cec3c440c18006652a05ec00332961a92034c003136e45dc034943a807b00f405e83e504da33ba05fc03d017a0f8c1368f90817b09b47c3403d84da3e2a00fc01f06ae2702016c003007a1b0401681e9015607e448380bd1ef60adc6f58ae3020102f600186b903d207e40eb80010d82154c3068d991bd6042cbae83df1fb60904b5540ab8006079c2a989b4814b000c686403d800600f46f58003057a2c247a8403d80061b04a8081011ea22b8c00182bb1ff900b600180a5049600f400080c1000602ac01680df040e03c41258603017e02f2071c00301c503c610386c10006092c30380bc81c7181c02c977f04e500b600180e50156029403d824b007a000406f820701c61ac436081010c0e51641bf80c300a618242db94650042413cb95853f14360f4401640e38006092c07181012c560f743bb985481c7000c052824b007a000405587ad08ce0b5c4b540df815630cc06940bf8006143c08486072c7246bc36990990cb202fa069c0031ea1030e0018f26817b000c1f740ab800602a405280ab0a1e068401e8001017a030c06040c986fe1d82061c6b90202030c1bf865b1201030600188e5329902f600180a5015200f400081a10156030406185cb0179030e30383ea8183000c0d080a5015200f4287865b0156000405e8263017f075c8b440bd800604040ef8dc9058a3b4a01ec0030342028431d826711ce00f2055c003014a02ac28796c71c521b0405e85370e421c7c8c980b30cb6536205ec6c12ee102ae00186c101520274055850f0342125405e963922d21eb40eb817b02a902f605f80bd04b102fe3b2948106fe5b3205ec4950ca2196c41340ab8152027436088e72bb22fe2054c003049502960528003039e3b5a052c0032d960dec0808deb15a60b8c003836b1179026e1f09716812f278c14a40898c2621da03dc003201d01c600185a52bf21d641d38069000e5cac24198772ec901ae001941c80d3000c4d8941d000626c4ca44067848614b40e6405b800657f202ac0031e0218ec6b0405180063b3a025c003008e08142ef851b16b1011600189b4807b000c0ef8832806b000c3c440338c761b4a014d7dd0875009e0018832803b000c0818343032e0e0200cc55128b62302008c2290021005e7898f49043e3f72008c227002233746684011846e259a001c027002e000c0838019006a00a40a28011053e00740e5815b030a48742a8909b307e0da4193870d0095004601a834f007a007401a8003003202f4065821301a2234c01481450002009c1ae80330236072c0c284170aa20042014c01d005100ce00180171eee006401982b71bca0f9c02a4029806a011400c800106ba019c2de80330006014402d802919023fc40b38179307a55b4093405b806a0064000835d0b7a000c0138be51a06059c0bc983d2ada0acc6714051806a011400c800106ba019c0cb83690b7a) (ReplayFast.packedGroup 6 0xa240d24135831e32ec17a8cc881f704d407d803e826304c4554803e824f049c444415f82b6057a0d7c27303dd064e0d782250325077608d81dd07c60142105c20b053d000e20880030519065626b828c82bf057c0ca428187aa0a3213ec0330d4909ae37582698b5207920e0d26b0519026602c804304f9022e415849f01da5bd493c935708ed018653a80070381007600e84cf00c1007626080990aea15cc04540018002007212cc00106b903e600080f884970004418423580025442114c0010521087e000889c843b00042a0420d8002246a104c0012a99081600088ce8403000410041f580020c920efc00103bd07ce0008b40838f00045c541c580022cd20e0c001172906c60008b3682db00045c7416780022e720a0c001149d03c60008a4881df000452a40e38002250a061c001154102d60008380815f047c06d40ab84a2094c794866304a60944652957a81175b2cbf6808a81331304279408b80020e040df407f8b6a096415b407d8cee100c549800b0036450a039c229205100fe000826a806700cc0f3803f0342115431d86d4807f115405586d4806700cc2308693314a15ec2c085870aea2acc4014033b14a01f401f803300e500fe03e86930c3600fc01998a500fe0824488933080ff01f40198453314a1a8440183412d72050203ed8a5006652d201fc03312fe00fc22980a880e71bbc225807c807f00fc078897f00e60ada03ed4b508ba42d42af828b038d01ce09181f3018500fe4bf8033100600cc43586a10c3625fc0f68b0f001604743b38341007e21ac350861b12fe4d6c0a0403f807e47a411884fd0e2100fe2ac97388067117c230803f00e62364019897f00fd00ce230845500fa188c30a8033034101fe33f81a080fb118401f84550db2194404c804480e762942308049050100fe230803f0362012e26f8073213500fe230844d08be1624c5285d2806f009c025848a802301f41ba821305da00d4008803700fe037c14c84cb007e0aba008c00106ea084c00882ed056e00d438086fb004630e423780af0cc2486c152808301165dfca8e81c102f605b40e28fa701de13bc10f8e80815f0dd401a8c3902cd01fe1768375006a1c0411a80370e6e037c0578203001a434c03f824a815f0dd401b80df006a1cdc237807fb2a600041ba8a570ade00d438086fb12b608bc2ae8023042608d4102807f03ea0e040ad853d0afe0f6c367407fa06e087201bc00105da15741ba80350e061c0410998b5056e00dcc22981f31ce08441a9407d85da15741ba80350e021bec109820500f90046176855d06ea00d438086fb04260814008807d85d608ac054823f303e080c61c8009001a01fca9d813105de00d4057873701be5fa4ac986d08023654c00089c105da0adc2ae8375006a1c0437d8235040a02d423780e3051a01bc0b38011308a1cdc06f821d00fa589c106421d80020ce492b82e72e6e09a40c2853d07b6414c160420d843a336c66782f31951004600082ed016a0dd423780e302ce0adc4e0828d00de157401a87030df65c5cc7382ab0826004406f8171206e083410e8cdb19690046c5a8d1304220a9c008416786ea00d438184a710e615741ba80350e021bec0b382efb16a256a0b3c03502f6434c47740e380020adc1ba80350e021bec10982350cc20a940b3951d01c60704170817b01de2b4c10f8dc0838317144ad41678002084c15282b70e060bbc9fa98e71e46083410e801119b6059c0b881c115a63702177c0010aba0b840ef818524b223ba05ac00105da15741ba80350e02607c1018c39308a037c05a87eb28920b840ef885a816b00041ba803505da607c61c87010406003486982b7138202d414642ed84260dd4331803f12550bae1ba8b4885c3000417042e3800229540108ba285bf023c14642db88220a3216ccee91dc60f8c76f42cf81260a320eac2cf0ad20752164ca090591075607682cf3086202c2b287db0a320752164c001167903a620f9351051901c64a582b6803f000414982370b765b44b6580710a961684267801f10a61d945ad88ec803f000403884cf003e5b4414982d908122cd2038c0012d965b4414980e9046e0a34267801f00e206441648b91170616545c642c980025b445e98b390002007cb6882c9166901c600096cb2da203a403842d980025b2c59b4071957a2ad44298ab7157201c424e8abe859302e489583ad10425a0a0a3c001028d0a4e0008a34846f5fc41bf823711ce1b044d68548851b1d5c1464071800216940388292851b0004599422b898a0dd413b86d484171b3404241e190ee040a0bfcc0b061230620b1c163039101a6034802c82c70c3c0ab40f38c5a084205ac06f016903be00082c8816b33ec65982f3014902260898176810b078405283e502c900c6018830105fd01a618583091ce900b679c80c3061a388a011c2130aba1c6c07485bb223a5f2435e86b90046445c99187450cc622e436386910e8a022454e802d2af65294054402d80021d1410595612c92580c1ce953b02666112011d2352f92157438d8213005a1d0444a86630d8e0ce40d0802304c900b6bae802d020e1cec0428163038e084c2ae84390d225f2435e911d0e3616ec39287f701a65fcc11280a504562eec05a82bd03c20f840bf81490fd64dac4df828c805b0004074873b010a058c109855d0872)))) (q (q (ReplayFast.packedGroup 6 0x6ae0f18298834b078c357409f83c6027a04ac3e10129066e1f083c483230f841e5415387c20f1a099c4150519042625e828c82030ffc14640ed88020a32075c3b50519039e332828c81cb1984146409181220a3206dc659051902e61fe828c815f0f6414640a38ab20a3204ec2130165001e0e280071471024e24081b0811f071c0038a6a81172bb40f9407583d60e8a010c3590005007e333828c8037001c010847100365b44267803f01d601d400f84d32fda04041c181c480eb0084238801b099e00fcb688557000e01d40e79777229251940c9820d038a07cc51480a3059220b48999945094202e420d88232d0610fc1d58685075a0a3426988e280eb01d405b407989a60a3203ac0210036133c01f819101d65b4400381c503e6167420d86b7015e1444b81401b81ca024c01f81910042001c15480fd0b2601d40f9802305922154425884d01160714084819300f2023c957801b328a150c5464093804203b40d58471020e077cb6740218126008400380e5032203f40f985932a86064c00882c902665282010c09300420a3406d809d01cb001c17080b6813b21b4213857d1c5203940e982c92132156c00381ab055203f494b8153247a1c7c40d924b2c0d0086010809d01ce007403040e7813a0f84003801e813b027407e408d811a00fa04ec021013a0f840cd8007055206c405b86c1034a00fc25780e7103e0dbc82a41a5800e01e40f1892c8337001c11b82e28043024c01080b701fa06442a2975902671f4442540db800e06c2049c007012502be3a6874f0326078c4fb40a38942584204ec00703e5024e00e81b080eb1adc0ea401b86c6000a00cc075002f04cc01f400f802e013c986909d0c46538c00c85070dfe15340f481e3001e0624ae6815924ae024a007c04f0c46538c0d4800f0af2076a007c01703d2013c311804b261a4274a7180190a0e06a40cd800f048608fc37f9153013a19f4b8f801a813b013c311930d29c6006428381a918521b4200dd6470c71003e007809d015d003e0f1816b097609042838c290352454c0f4958f0146006c007854d219e04b406d40a38a9a078c01285f93022028c11a984d09560f5cc7986330da1066e00b804f261a427431194e30032141c0f481e32b3e493c869809383360092041c23f01b204c200cc04f0c46538c3a581a4802f010c00b8623261a4274a7180930975005e482804303c607443a5861f24fe538c859840507ea1d7c1ba821322a6020c90d8017040a137c29a801902b217f42374017811e454c164821301260adc26f808302d205ec11a81df13022d6c078846f2af60c642c486810c7245ec319821b0672005c4ba83091de20b2c78d41b38afa012c23241af952661f20d2c75f03c9067e9f2803d807a000a0b3cceb07c60fa467441659f123e141f28cec81e306e4078414784fe3a0a091c27f1d0d043e13f8e8481eb114c8b040f1837606f408740e381e212b40a04079851a064c58f884b210620ac03c81b1094603b41e8847f08f6159c16181b280f3067c03c82c9223a07ca03cc29303260a340cf80f501c613149e2816706c2059403c84a916a903d60a3872501ea580408f81b7024503d63608147052613140c9828d163e212c84185710afa160c2c28425034a039408f86b5036e0dbc0df87a7048a1c7c39081d711fa03d405441a5883e160c2be86c10526064c1468b1f1096420c26285b910d2149429c85370f520dbc35a8435038a12a416282bd1eb1067e14681930b220ddc2a291910b86147442590832e920b140da41939486001c15c416383b200fa06fc193047606ba034cdcf199100b6016806902c5004600881a9034a074439b81e304264cc40cf825e802306a40d280df0db2078c00881d10e062d241db812b051a4cdc06141a583c600440d481d10e0607bc5a4828d266e06943319377076e04ac06141a58022069412f41ef83c600440d481d103de16ac105825f2c920adc05094293245082e0f785ab03c606a41098663077e1b6413b83bb09b507be54381e38352074402d8ac503cd074601a81a986ea016c9ff85b104cd0696158822b004600d437d8701045e098c353895b123e643c368812b15fe01fa0cfc22f06ea00d437d87010022098c13086a712b6247ca14807f0c6e1b420c7c55b0519048e49686c128fe1314343819f2ee21b5445f8537258a078a086c2472a39038633b8b0f0d3e0742061d3dd199502ee12e97c3056d02de4ff8007018501c612b8070813f048c0014021800e008415d407b831e08f4028400380f60694001804908c22b6430d83cd0a9a2bcc070809f014604340d4853107ae0fcc05b984d017506a603d81a500061184c3b8ad9079a15340868ea312f2278c060410d80f606940018ad908c2135c086416d82da001c53740038352069403d820b051a135c001805a8353069403d803f03de06a404e8ac3018107be0d285b300f506960d282d1007d06960f7807b034a00cc042805b051a000e001940d13c507be26881a580f6016c353804480f701ec0f340bba4021aba05bc5730ce60e945a7407b84ce02dc03d80bb09ae09cc146805b213a082a05dc133137e1b5a05bc07b15261b34099407b807e022413881a503de0b7405b80bb00f603c4139c4530d9a09ca0a4c4c90519043601f80a500b60434259814884e7132414f828c83df) (q (ReplayFast.packedGroup 6 0x17c2d380570c46013c08c87eb0096028c9a680b121b6006406a8a63018f065c09c40b18b7a15dc09c80d508d5017e02b87eb011a01b402f85bd0271028e0f480a301aa033c4ab811b24e604e2051c1e915a2059c0c2405f80ae006c3f5804f009607a4046806d1302017c1dc813880ef006cc8780570fd6013c31181e9064601dc0c8809b0b4e1bf49a4802b01aa255cc1381390b7a131a03bc7eb0646006c311804f0232003c02580eb059e007c8a080a302661b84298818b2626054409e8a6323461b4c11f802315fd015eb68801a8057643c23584210139006e986801b0b42188c02783af0381006e3f58623009e0ebc167801b0592007c19187430e96275a00dc01b0fd6188c02783af059e4c34273800f0326046410b87250de605041aa831701ce00ec058824102e2055c0e480a501a65854015805702aa01dc09d87b30f92052a058c1a70e96062201dc15b022e04e40ca401b8fd6188c0278119075e0b3c0078193003600ec16481790162093c0ca803f05461b62058c6f303061d2c762403b803e075419193248037003c01d801b057500ee01d819280371fac311804f075e0b3c0078193003602c4771400f845e003a058c49b009e188c1d585912ea621344118bd1016211541d781c520b604240d8406d8c46013c3f583ab00da023416780c7075e08bc0c9814d02be05b42c883ed05ae12dc0d8416d85ae0aea0afc08d059e057c1648ee3095e0aec01180b5044d057e691816c829b188c02787eb059e0ebc0c88081018e04640f4815b02be061c0a6895701b21a9411f4185934a00920b3c23f014e00620b2c0a10b99038e16d816702c9006e00d80e282f3006c12c417780360daa0b6c01b0439052e00d814a82d3006c51e4147803629b20a0c01b052503960728109014504d60fc80a8824f185c153411382ee044c0d64123832601cc04cc4a50131046e92786ec81074d340c28159010504660c78551032103be00d8141149a103c07741178a7205a4099407b812201ea083c0f7020d04460df8712821f007c11640fb8c3a2ca204cc4af02d9025e22983ae810f2a3c09f82c680770d540a14027812e3b8c0138035056e2c2c07380fb1d1a026477586a5010e00dc76f860f07ca00ec66590ab04a60ad201bc3af01a200da07dcee304a207dc665811907ca00fc76f80d5075d026634282b1012e00d415b80e70ca2009c58581431dc607c40d080a901323b7c1f28ccb04a60bf204cc0a1186230bc771804903220ebc2d380d5089a04640888ccb1ba20cec04c4097812e009c079c6a50db1025e77180350db20adc013869f010e025c01f803705b2024204bcee3010e1b64013869f006a0adc36b829d01a23abc04b82b301223a7c99480f2812f0ebc16c40878232044408b8ccb1406374201bc03f0122021c1d74027804e01ec01b809730fa03ec0488ab1021e09b408d811102f1043e75381111b8903eeaf68002812f4f9454980fa806f009c03d848b07e202844de80e70da5009e03d8123021e00dc44480270cee069432d8096806f00dc091810f03c606dc30e987d008e0ebc093826d0269049e75283e307ca3aa44f28cb8821f078c08d810f050e09b477081b71d4d048e091811b050e09b41428ee11d4e4f946a941238182048c0198127050e04d60ee89e50005049ea4e8edd13ca0f946634123824606bc07d41238182118409181dd04da049c9f28ea4824f0f8c9f28ea88247279466583e51dbd025e30d812303ba0f8c0a3407b856e00d610b807b012e049c036969f006a088c74b8119297a00fa093c217012e01ec01a81272e4252f40ce4127812e3c24bcf807a806b085c01a812700f61b341324035806a04d4665419d991a00fc08b8cc2826b025c1118e9e821b0284a824035806a025c7844035806a025c69b4035808201ec6148e13006a064c0a18eeb0eda3bba04bc07b026a01ec3188217215a01ec098810d042e025cc8641358c62085ca8f410d842e01ec318951f2d4903ce64d813681830304013407b80a2067403d9897021a077a03dc22504323a1a028c07b00a2085ca8e407b80a203cc10b807b026a30cc0984135842e011cb018135047a3b9c17a8eb680a3077c0f781eb2342068c02881f5044a07cc74d41f59dca07ce3b68035032507be0f58041042e5882079c1df042e195c0f591a1008203cc0d1ce9d044a3b9a079c2030bba068c07981eb83d608f43c740f38bc2177407941eb9d32088c66241a383be085c0ba951f099a0c34028c1a3044a01420f2c01b0451077e10b81df04761d54112951d1d25077e761823904423314a8e8e98838301e40e04107883e041a02ec05d0129076e0ca82da83b3187c0c841d7830a061c04681f483ab023496541d3839604da051c0a3050204ca083c281092502560838094839f041c5df40ff820e03fa09cc10703bd00fe09c803e826f04dc01f4195832a00fa048c091007d072e16f803e81ab035401f41c789a200fa0e1c4c5007d04b6096803e823f047c01f41bf89b200fa097c12f007d04ae095803e810f021c01f40cb819600fa068c0d1007d0336066803e825304a401f41bd839600fa070c1ed01c1048e0918050821f043c08d407d83da01f2064c197019105de2f98176837734bc0e84127824e61f20bfc17f038506e60d486d8836715bc0d941b78bfe0a5a0dac1e30555) (ReplayFast.packedGroup 6 0x4e4117819308b2002424d829500820c4c191817105922554379870d02ae0d5408580ee8083005c01581f901ae116c15880cf000604e400d822f08b2002402086630aba24c412d802b002e035c22d82b1019e234c004979b0dfa01d2020d45f027216f401281730052620c0a7819921b605e45a5402983260b24379897d0e1a3f3c0ab82e91fe900960c982c90de625543868040803700ac00b845b056208bc224845901ae033c004800301020094272801b02f604e40b7817d0052255493980ab06821b9c0d0914103f213ac164803104e9006e0158017019e116c06b822f08b200241588081004a064c021824d03f20a5400d82c90de601144aa870d046501162cf813f0e1a0a0c75c401b856200940ac855d229a167c09f867b0035010e043804301ba53c2021c32302ea25543864009802e0022015c0030292005c02286ab026a0adc0378127096e01242ee90ad005618840fd822f0326010c0d6402b88de00ac2da4049802e011435580a9009a005c022822f03f20adc0fd86170d56179400184b72da2052411f804904de01740bd80de809304e40c9835504c20324024404d808a005c0fc82b70c2e0142022c4b7009a0114001950902ee3742026c4b7008a005c00480030d4a158411f8bd100565ffa022c0452da2000c00b8009096e1a940da8193009208fc1aa8121011200ac052404982720aec0d882e30b222142022c0032da204e40228209042a0012022c0032da217b409c40418062055a00bc041008a011c1338045008e005c0f34045828a116c0354041808a005c001816503cd005e00b800308b62a4c1ad401780b601040f4801700920116133845b00890126001805b13ca5b4409c815b009a115c07d86770c3a1b240338048809b2a8c0f34049947e16f4056833f032e049402640178006005c25b987d005609e200bc0030b9a028422d83f08007071c001800f00b6099c0f380491526005a024c08d13ca013a007c6a50091000e001800f01aa039c06d8b2700b5003e0078ee3001e035406681290066067c36a89bd041d003e06a80cd00ae04a408f81e303260084b688033001e4d944de803c80af000c06a8057026e2794060405781aa2ac404f400381aa00cc066806d000604a402c805f017e015a001c00304da038a036d3e5137a1b4a02fc2cd056d016606a803303b604a403d405783ba0242027c6d901f6016a024c04908d1012e35286d480930004054404380b2025200ec61b0c2a1b4a004c01d00f2010c004804a80270dc405b400b86720682004c01d0212010c00e80ed001203d426f801d01da010c2298009020202e4000800b002607f405380ff00c601fa009c0430002007405c80ed0202114c004925300170d6c00580132a09002ea47807f027216f40ad9462801300240058049009d010e0ca801d8002003400e812d0152015c00581fd04f6186c0cd80090d920384097812d054e02ec26f81bd0aa205ac05a81e518ea017a00ec097000209ec0248009003a010c00095170336177434f813500ed0076021801d001a04e40ad85bd0002137c2a880970012012402fc2a728c601fa026c5bd06764a72021c043000200340b7817b1e52187c1d780010086015c22a846f088a114400e800d02f605bc09c85bd1e5255ec0ec84df067d0036000827b001a01b4026800100be002402480430106070c05481310c3604140cd815b0aa2075a041c00100be01241538043001201b4026801d039e16e404180a9026201fc30d95bb02b6066c2a8956c81070604098405f80be01b4026800100ae012c0a984df24d2015c0f680a9025601fc2a88b65268a493c0ae802480bf000402f400d8002003402fc05f009207f202fc05703410036026800100be020c30f83af001a434c118408380020134016405f803a00440c9804d0002114c228844501060a3c103805e8107004430f9779046205fc19f407781060ada036c00b0135013603b806d009a026e02b8001012e032c054409780ae012a041c2110b6901de026845109f2054a036c04d00ae012c026806d075e178402b81c300ee40dc1004077800201340d082a102a6137c04d833f058d01b6000827a80bf30bc19f404b800209ec02540578c36025a00ec1bf003a5b44000804b0d3e0ebc004800b0092010c027c0ff06b5012e05481a100920432015c0a700b203fa00fc3550325006e26a8102801f0aec25181b08003007c3f5800f00360004222845108aa114c02b8623009e012c0f481c7029208fc0c8809b269200ac09c802902b603c41a0833d134a20f2015c01f0002006c0a4809b0fd6115422980570c46013c08c806d010500a609c85bd01e2162200fc7eb001e0c8c00d800108aa114c31187430caa045411f886712b5003e007801b00021114228845508a6015c311804f0fd6012c0f481c702920644014823f03260b2437981390b7a00ac040801f0b124d6c089402b8b7a03c42c4834126b6269406c88468053006c000845500ae01b45e8401f8102031c5e8400180ee1b64027805f001e0004a25819305921bcc0bc8ff48003017c311804f02321fac00082cf003e043c29b813280031fac191801b00ee643c02f8623009e07a40c885a7237602742f7802b052a008c3318029000102763118867013901de352801a80bf006c3528623001e01dc871870d26b60664b0a801b321e))) (q (ReplayFast.packedGroup 5 0x6540e94005800a0502003c1e30042064a002c00300120b24002800b037a001c0f292ad03261d7c43c8317165a003c4f0826b1699003e0de800703ca002c00482c9000a151c2c785c3109644fc7c186b1255a064c0d4875f062e56f439889e10c7e1bac36981c304d2232414d81468017022c003c0050b7e001c0ca81cb031e16ec16982b701ce00ec0dc82db0266064c29580af0042518c000800a800f00140038009059206f400980b70536024c0e182132be6577c0b481bb0325002600180050b7e00440c981bd0046079405a800f002a023c03081c3001212a41aa81cc802b06f405b80050b7e008c0de80110326003c003809300124bbc28b884a800f000c003400f8006003c45192a30495003e001821f0536023a004c1cb01c900160b180fc80070024002800301e5002e038817b00fd000e1688002800b001400582b6800b5b44002822f03260c4c31f800306460b24379872b1106457400a80e680170b540014005800a5b44004801b0005001600280090016003c363827d0d4a03a403e89e50079003e00486d5032e001400581e900123d9430b811d03661d8c2de86bb0166003c0238a630aa606340f0967f05ca5e7c08380310109003e00481e7001d002e0048005032e08bc05e82b101521d8c00b805501ae002c1b282b70cc61c32005c2b11e160ab400580f702c1005e05e8024800b084c0148005002e065c2de8009005600b436a805b0d26279401e801908c6113c8cf86510ee500660048a93003100b60028009009500ae0048033009500a600b96d1045e002400186130c22048a012c0090da900163638017000a185c30986150152016c1568f2901ae0192002c6c70c565b441588005032e16f411780090006645c3628103034217bc0d98935032602642d398e300e5005e00180e7002d006e09c80268013000c004801785aa0ada00ad74d01f90026b68802b002e08bc0c9845b0892116406b80cf0012000c21684b70562006c012802d06460b2402188d3250600a408d870d01fe064c19182c90de600540298063257e0a3c127802e805300ac00b80d708b60ac40678003045e064c01284b7003600b419182c90086234c22c80090052493cc418041029d010e0a086f5016d0106a4f85bd25060314bb491eb033203e2014c0030056005c067822f096e116c158801b004a00b40c9832305921bccc73870d005100b60c981830b3e639ca52815925960b2438686f3005303fc0344025803600ac22d8017056212dc117845901ae033c0048003027216f44698041005a097412a945f0cc600940b980292fde47acc41402d864605c44aa870d0059010601580170006) (q (ReplayFast.packedGroup 2 0x1c0028013006a0adc00680150002003c03f40158026001476f400d800a3b7c001800d0c2a00fc06883ae801f0014006800f265204da009c3ab000a004c771801501861b2c7764015800a00d415b83ab018600140a082b504920afc74f4013800a126c013400f8006007401b400b832a00140134009800a) (ReplayFast.packedGroup 1 0x50416b80050286050400282b5003e000c00080050352044400881d1234206ac0958e410372643c004825303fe00e2000c00b0282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37405 : (runProg 6 (evenMask 217) (s37405,get4 s37405 0) p37405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h91 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37405 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7777,(R u1 Z3 1)⟩,⟨Z932,(R Z5063 u78 78),Z932,Z932⟩,⟨Z1876,Z6102,Z1876,Z1876⟩,⟨(R u49 Z2525 49),(R Z7175 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3862,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1107 24),(R Z5190 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2022,(R (R Z6698 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z7299 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4350,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1320 26),Z5376,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2203,Z6846,Z2203,Z2203⟩,⟨Z2983,Z7419,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z611 76),Z4732,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5760,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 Z2324 109),Z6987,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,(R (R Z7611 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R (R Z7831 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u24 Z994 24),(R Z5085 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1924 109),(R Z6258 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2557 113),Z7200,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1139,(R (R Z5248 u27 27) u91 91),Z1139,Z1139⟩,⟨Z2053,Z6737,Z2053,Z2053⟩,⟨(R u120 Z2774 120),(R Z7321 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z383,(R (R Z4504 u27 27) u91 91),Z383,Z383⟩,⟨(R u76 Z1458 76),(R (R Z5447 u27 27) u91 91),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u107 Z2226 107),Z6886,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),Z7456,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4774,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5781,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z7018,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),Z7693,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1017,Z1017⟩,⟨Z1968,Z6334,Z1968,Z1968⟩,⟨Z2648,Z7242,Z2648,Z2648⟩⟩,⟨⟨Z269,(R (R (R Z4144 u27 27) u78 78) u91 91),Z269,Z269⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5276,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u120 Z2083 120),(R Z6771 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2821 120),(R Z7356 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4584,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1510 93),(R (R Z5671 u27 27) u91 91),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2244 43),Z6913,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3099 u128 128),Z7517,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z772,(R (R Z4839 u27 27) u91 91),Z772,Z772⟩,⟨Z1775,Z5835,Z1775,Z1775⟩,⟨(R Z2457 u16 16),(R Z7053 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3378,Z7724,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z5164 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1988,(R (R Z6530 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u120 Z2671 120),(R (R Z7271 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4218,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u24 Z1227 24) u56 56),Z5310,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6801,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7384 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4650,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1538 26),(R (R Z5693 u27 27) u91 91),(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u45 Z2300 45),Z6937,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),(R (R Z7563 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4868,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5988,Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z7128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7749,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R (R Z7786 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z960 u27 27),(R Z5067 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1880,(R Z6170 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R Z7183 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3873,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1111 24),Z5198,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2032,Z6713,Z2032,Z2032⟩,⟨Z2754,(R Z7303 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z354,(R (R Z4476 u27 27) u91 91),Z354,Z354⟩,⟨(R u26 Z1324 26),Z5394,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2210 43),Z6850,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2993,Z7438,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u24 Z1636 24),Z5766,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 Z2328 109),Z6996,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u128 128),Z7618,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,(R (R Z7842 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z998,(R Z5093 u78 78),Z998,Z998⟩,⟨(R u109 Z1936 109),(R Z6285 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2579 49),Z7206,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4002 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R (R Z5252 u27 27) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2060,Z6749,Z2060,Z2060⟩,⟨Z2778,(R Z7327 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z390,(R (R Z4512 u27 27) u91 91),Z390,Z390⟩,⟨(R u93 Z1494 93),(R (R Z5452 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2230 107),Z6895,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),Z7464,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4782,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5788,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2361 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,(R (R Z7704 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R Z5149 u78 78),Z1024,Z1024⟩,⟨Z1973,(R (R Z6346 u64 64) u128 128),Z1973,Z1973⟩,⟨(R Z2653 u56 56),Z7248,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z273,(R Z4158 u78 78),Z273,Z273⟩,⟨(R u23 Z1161 23),Z5283,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u120 Z2087 120),(R Z6777 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2869 120),(R Z7362 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u26 Z478 26),Z4596,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1516 93),(R (R Z5678 u27 27) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u43 Z2250 43),(R Z6919 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3103 u128 128),Z7523,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z776,(R (R Z4843 u27 27) u91 91),Z776,Z776⟩,⟨Z1780,Z5845,Z1780,Z1780⟩,⟨Z2476,(R Z7059 u16 16),Z2476,Z2476⟩,⟨Z3413,Z7728,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R Z5170 u78 78),Z1095,Z1095⟩,⟨Z1992,Z6556,Z1992,Z1992⟩,⟨Z2678,Z7281,Z2678,Z2678⟩⟩,⟨⟨Z309,Z4230,Z309,Z309⟩,⟨(R u26 Z1308 26),(R (R Z5353 u27 27) u91 91),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2175,Z6811,Z2175,Z2175⟩,⟨Z2942,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z596 76),Z4684,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1554 93),(R (R Z5699 u27 27) u91 91),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2311 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7583,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4878,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R Z6038 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z7139,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7757,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z7795 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z985 u87 87),(R Z5072 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1886,Z6218,Z1886,Z1886⟩,⟨(R u113 Z2549 113),Z7189,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z186,Z3878,Z186,Z186⟩,⟨Z1115,Z5202,Z1115,Z1115⟩,⟨Z2043,Z6720,Z2043,Z2043⟩,⟨(R u120 Z2762 120),(R Z7309 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4484 u27 27) u91 91),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1333 26),Z5400,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2216 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2997 u90 90),Z7444,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4761 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1657,Z5771,Z1657,Z1657⟩,⟨(R u45 Z2332 45),Z7002,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3210 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R (R Z7852 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),(R Z5099 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1955,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1955,Z1955⟩,⟨(R u113 Z2605 113),Z7220,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨(R Z1147 u88 88),(R (R Z5257 u27 27) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2072 u56 56),Z6762,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2787,(R Z7343 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u88 88),Z4562,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1498 93),Z5496,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2235 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3077 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4796,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3351,Z7713,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1031,(R Z5154 u78 78),Z1031,Z1031⟩,⟨Z1980,(R (R Z6400 u64 64) u128 128),Z1980,Z1980⟩,⟨(R u120 Z2661 120),Z7253,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z285,(R Z4172 u78 78),Z285,Z285⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5290,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u120 Z2091 120),Z6783,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7366 u16 16),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4616,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1530 26),(R (R Z5684 u27 27) u91 91),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6925 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u45 Z3111 45),(R (R Z7538 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z811,(R (R Z4848 u27 27) u91 91),Z811,Z811⟩,⟨(R u43 Z1789 43),Z5855,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2484 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3455,Z7734,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3816,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1099 24),(R Z5175 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1996,(R (R Z6600 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z7288,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4248,Z331,Z331⟩,⟨(R u26 Z1312 26),(R (R Z5357 u27 27) u91 91),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2180,Z6832,Z2180,Z2180⟩,⟨Z2958,Z7401,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z603 76),Z4700,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u23 Z1580 23),(R (R Z5706 u27 27) u91 91),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2315 109),Z6960,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),Z7592,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,Z4887,Z883,Z883⟩,⟨Z1863,Z6048,Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z7152,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3524,(R (R Z7765 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R (R Z7817 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R Z5080 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1890,(R Z6236 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z7194,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨Z2048,Z6731,Z2048,Z2048⟩,⟨Z2769,(R Z7315 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4492 u27 27) u91 91),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1428 26),Z5415,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2222 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),Z7449,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4767 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5776,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u45 Z2336 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3235 u64 64),Z7688,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1964,Z6316,Z1964,Z1964⟩,⟨(R u113 Z2616 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,(R Z4124 u78 78),Z262,Z262⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5271,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2079,(R Z6766 u16 16),Z2079,Z2079⟩,⟨(R u120 Z2815 120),(R Z7351 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z405 u88 88),Z4572,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1503 93),(R (R Z5666 u27 27) u91 91),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2239 107),Z6907,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3092,(R (R Z7488 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z751,Z4804,Z751,Z751⟩,⟨Z1770,Z5814,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7044,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R Z5158 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1984,Z6514,Z1984,Z1984⟩,⟨(R u120 Z2666 120),Z7261,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4206 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1212 24),Z5300,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u120 Z2095 120),Z6793,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4632,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1534,(R (R Z5688 u27 27) u91 91),Z1534,Z1534⟩,⟨(R u107 Z2276 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3134 109),Z7554,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z821 76),Z4863,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1819 107),Z5872,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z7739,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3858,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1103,(R Z5180 u78 78),Z1103,Z1103⟩,⟨Z2017,Z6682,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z7294 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z4274,Z344,Z344⟩,⟨(R u26 Z1316 26),(R (R Z5362 u27 27) u91 91),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2199,Z6837,Z2199,Z2199⟩,⟨(R u26 Z2965 26),Z7412,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u76 Z607 76),Z4708,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1601 93),Z5755,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2320 109),Z6967,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3189,Z7601,Z3189,Z3189⟩⟩,⟨⟨Z922,Z4901,Z922,Z922⟩,⟨Z1870,Z6072,Z1870,Z1870⟩,⟨(R u113 Z2521 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3550,Z7770,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z7778,(R u1 Z4 1)⟩,⟨(R Z933 u90 90),(R Z5064 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1877,(R Z6108 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2526 49),(R Z7177 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3863,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1108 24),(R Z5191 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2025,(R (R Z6700 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2731,(R Z7300 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z351 u87 87),Z4352,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1321 26),Z5377,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2204,(R (R Z6847 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2984,(R (R Z7422 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z612 76),(R Z4751 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1625,Z5761,Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6988,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3203,Z7612,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7832 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u24 Z995 24),(R Z5086 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1925 109),(R Z6260 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2558 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3926 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z5249 u27 27) u91 91),Z1140,Z1140⟩,⟨Z2054,Z6739,Z2054,Z2054⟩,⟨(R u120 Z2775 120),(R Z7322 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z384,(R (R Z4506 u27 27) u91 91),Z384,Z384⟩,⟨(R u76 Z1459 76),(R (R Z5448 u27 27) u91 91),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u107 Z2227 107),Z6888,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3047 u91 91),Z7457,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z694 u16 16),Z4775,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5782,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2357 109),Z7019,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3260 u128 128),Z7695,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1018,Z1018⟩,⟨Z1969,Z6336,Z1969,Z1969⟩,⟨(R Z2649 u56 56),Z7244,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z270,(R Z4150 u78 78),Z270,Z270⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5277,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2084,(R Z6773 u16 16),Z2084,Z2084⟩,⟨Z2827,(R Z7357 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z455,Z4586,Z455,Z455⟩,⟨(R u93 Z1513 93),(R (R Z5674 u27 27) u91 91),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u43 Z2245 43),Z6915,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3100 u128 128),Z7520,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4840 u27 27) u91 91),Z773,Z773⟩,⟨Z1777,Z5836,Z1777,Z1777⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7054 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3380,Z7725,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z5165 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1989,(R (R Z6532 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u120 Z2672 120),Z7274,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4220,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,Z5311,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z592 76),Z4673,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1539,(R (R Z5695 u27 27) u91 91),Z1539,Z1539⟩,⟨(R u45 Z2301 45),Z6939,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),(R (R Z7566 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4869,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z6012,Z1849,Z1849⟩,⟨(R u113 Z2509 113),Z7134,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7752,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7790 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z972,(R Z5068 u78 78),Z972,Z972⟩,⟨Z1882,(R Z6172 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2530 49),(R Z7184 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3874,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1112,Z5199,Z1112,Z1112⟩,⟨Z2035,Z6714,Z2035,Z2035⟩,⟨(R Z2757 u56 56),(R Z7305 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4478 u27 27) u91 91),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1325 26),Z5395,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2212 43),Z6851,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2994 u90 90),Z7440,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4758 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5767,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2329,Z6997,Z2329,Z2329⟩,⟨(R Z3207 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R Z7845 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z999,(R Z5094 u78 78),Z999,Z999⟩,⟨Z1939,(R Z6286 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4004 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1144 u88 88),(R (R Z5253 u27 27) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2062,Z6751,Z2062,Z2062⟩,⟨Z2779,(R Z7328 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z392,Z4554,Z392,Z392⟩,⟨(R u93 Z1495 93),(R (R Z5453 u27 27) u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2232 107),Z6896,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3074 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,Z4783,Z724,Z724⟩,⟨Z1731,Z5793,Z1731,Z1731⟩,⟨(R u109 Z2363 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3322,Z7707,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5150 u78 78),Z1025,Z1025⟩,⟨Z1975,(R (R Z6348 u64 64) u128 128),Z1975,Z1975⟩,⟨(R Z2654 u56 56),Z7250,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z276,(R Z4160 u78 78),Z276,Z276⟩,⟨(R u23 Z1166 23),Z5284,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2088,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2088,Z2088⟩,⟨(R u120 Z2872 120),(R Z7363 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4600,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1517 93),(R (R Z5679 u27 27) u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2269 107),(R Z6921 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3104 u128 128),Z7526,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z808 76),(R (R Z4844 u27 27) u91 91),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1781,Z5850,Z1781,Z1781⟩,⟨Z2479,(R Z7062 u16 16),Z2479,Z2479⟩,⟨Z3451,(R (R Z7729 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨(R u24 Z1096 24),(R Z5171 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1993,(R (R Z6568 u64 64) u128 128),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z310 23),Z4232,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1309 26),(R (R Z5354 u27 27) u91 91),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2176,Z6812,Z2176,Z2176⟩,⟨Z2946,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z597 76),Z4688,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1560,(R (R Z5700 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u45 Z2312 45),Z6949,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z7584,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4880,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z6040 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2513 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R (R Z7758 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7796 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z986 u91 91),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1887,Z6220,Z1887,Z1887⟩,⟨(R u113 Z2550 113),Z7191,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3879,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1126,Z5203,Z1126,Z1126⟩,⟨Z2044,Z6722,Z2044,Z2044⟩,⟨(R u120 Z2763 120),(R Z7310 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4486 u27 27) u91 91),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,Z5409,Z1413,Z1413⟩,⟨(R u43 Z2218 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2998 u90 90),Z7445,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4763 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1663,Z5772,Z1663,Z1663⟩,⟨(R u45 Z2333 45),Z7003,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3211,(R (R Z7629 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z5101 u78 78),Z1003,Z1003⟩,⟨Z1956,Z6296,Z1956,Z1956⟩,⟨(R u113 Z2612 113),Z7222,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z4020,Z255,Z255⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5268,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2076,(R (R Z6763 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2801,(R Z7344 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z402 u88 88),Z4566,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1499 93),(R (R Z5663 u27 27) u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2236 107),Z6902,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3078 u64 64),Z7484,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4797,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,Z5802,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3352,Z7714,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1035,(R Z5155 u78 78),Z1035,Z1035⟩,⟨Z1981,(R (R Z6446 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2662,Z7255,Z2662,Z2662⟩⟩,⟨⟨Z286,(R Z4180 u78 78),Z286,Z286⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5291,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u120 Z2092 120),Z6784,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7367 u16 16),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R u26 Z1531 26),(R (R Z5685 u27 27) u91 91),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u107 Z2273 107),(R Z6926 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3113 45),(R (R Z7545 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z812,Z4859,Z812,Z812⟩,⟨(R u43 Z1801 43),Z5862,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2485 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,Z7735,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3817,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1100,(R Z5176 u78 78),Z1100,Z1100⟩,⟨Z1999,Z6616,Z1999,Z1999⟩,⟨(R u113 Z2712 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z333,Z4250,Z333,Z333⟩,⟨(R u26 Z1313 26),(R (R Z5358 u27 27) u91 91),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2195,Z6834,Z2195,Z2195⟩,⟨(R u26 Z2959 26),Z7402,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u76 Z604 76),Z4701,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u23 Z1581 23),(R (R Z5707 u27 27) u91 91),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2316 109),Z6961,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),Z7593,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4891,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1866,Z6062,Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z7156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,(R (R Z7767 u64 64) u128 128),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R (R Z7822 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z991,(R Z5081 u78 78),Z991,Z991⟩,⟨(R u45 Z1892 45),(R Z6240 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),Z7195,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1130,Z5216,Z1130,Z1130⟩,⟨Z2049,(R Z6732 u16 16),Z2049,Z2049⟩,⟨(R u120 Z2771 120),(R Z7316 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4494 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1431,(R (R Z5444 u27 27) u91 91),Z1431,Z1431⟩,⟨(R u43 Z2223 43),(R (R Z6882 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3031 107),Z7450,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4768,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5777,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u45 Z2337 45),Z7010,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3236 u64 64),Z7690,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1007 24),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1965,Z6318,Z1965,Z1965⟩,⟨(R u113 Z2617 113),Z7238,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,(R Z4128 u78 78),Z263,Z263⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5272,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2080,(R Z6768 u16 16),Z2080,Z2080⟩,⟨(R u120 Z2816 120),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4578,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1506 93),(R (R Z5667 u27 27) u91 91),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2240 107),Z6908,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3093,Z7496,Z3093,Z3093⟩⟩,⟨⟨Z752,Z4806,Z752,Z752⟩,⟨Z1771,Z5816,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7049,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3372,Z7721,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),(R Z5160 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1985,Z6516,Z1985,Z1985⟩,⟨(R u120 Z2667 120),Z7263,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4208 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1213 24),Z5301,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2097,Z6795,Z2097,Z2097⟩,⟨Z2893,(R Z7377 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4640,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1535,(R (R Z5690 u27 27) u91 91),Z1535,Z1535⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6933,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 Z3137 109),(R (R Z7556 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z822 76),Z4865,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1827 107),Z5964,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),Z7123,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R (R Z7740 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3859,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1104,(R Z5184 u78 78),Z1104,Z1104⟩,⟨Z2018,Z6684,Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z7296 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4296,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1317 26),Z5373,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2200,(R (R Z6838 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2973,Z7413,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z608 76),Z4724,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u93 Z1602 93),Z5756,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2321 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3191,(R (R Z7604 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z928,Z4903,Z928,Z928⟩,⟨Z1873,Z6094,Z1873,Z1873⟩,⟨Z2522,(R (R Z7172 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3566,Z7771,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R (R Z7781 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z934 u90 90),(R Z5065 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1878,Z6134,Z1878,Z1878⟩,⟨(R u49 Z2527 49),(R Z7178 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3866,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1109 24),(R Z5192 u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2028,(R (R Z6710 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2734,(R Z7301 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),Z4360,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1322 26),Z5379,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2205,Z6848,Z2205,Z2205⟩,⟨Z2986,Z7434,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z613 76),(R Z4752 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u24 Z1627 24),Z5763,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 Z2326 109),Z6990,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3204,Z7613,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R (R Z7839 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),(R Z5087 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1930 109),(R Z6266 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2575,Z7204,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z231 65),Z3970,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1141,(R (R Z5250 u27 27) u91 91),Z1141,Z1141⟩,⟨Z2056,Z6740,Z2056,Z2056⟩,⟨(R u120 Z2776 120),(R Z7325 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z386,(R (R Z4508 u27 27) u91 91),Z386,Z386⟩,⟨(R (R Z1461 u90 90) u91 91),(R (R Z5449 u27 27) u91 91),(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R u107 Z2228 107),Z6892,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,Z7459,Z3052,Z3052⟩⟩,⟨⟨(R Z695 u16 16),Z4776,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5786,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2358 109),Z7020,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1019,Z1019⟩,⟨Z1970,Z6338,Z1970,Z1970⟩,⟨(R Z2650 u56 56),Z7246,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z271,(R Z4152 u78 78),Z271,Z271⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5278,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u120 Z2085 120),(R Z6774 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2839 u87 87),(R Z7360 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨(R u93 Z1514 93),(R (R Z5675 u27 27) u91 91),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u43 Z2247 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3101 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z774,(R (R Z4841 u27 27) u91 91),Z774,Z774⟩,⟨Z1778,Z5837,Z1778,Z1778⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7055 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3392,(R (R Z7726 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R Z5167 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1990,Z6538,Z1990,Z1990⟩,⟨(R u120 Z2673 120),Z7276,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z300,Z4224,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5312,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6807,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7388 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4675,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1547 93),(R (R Z5696 u27 27) u91 91),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2309 45),Z6942,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7578,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4874,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R (R Z6026 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2510 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R (R Z7753 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7792,(R u65 Z21 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z5070 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1884,Z6208,Z1884,Z1884⟩,⟨(R u49 Z2531 49),(R Z7186 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3875,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1113,Z5200,Z1113,Z1113⟩,⟨Z2038,(R Z6715 u16 16),Z2038,Z2038⟩,⟨Z2759,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4480 u27 27) u91 91),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1326 26),Z5396,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2213 43),(R (R Z6855 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2995 u90 90),Z7442,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4759 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1652,Z5768,Z1652,Z1652⟩,⟨(R u45 Z2330 45),Z6999,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u128 128),Z7624,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R (R Z7848 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),(R Z5095 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1943,(R Z6288 u16 16),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z7216,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4010,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u88 88),(R (R Z5255 u27 27) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2064,Z6754,Z2064,Z2064⟩,⟨Z2780,(R Z7330 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z394,Z4556,Z394,Z394⟩,⟨(R u93 Z1496 93),Z5473,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2233 107),Z6897,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3075 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z736,(R (R Z4787 u27 27) u91 91),Z736,Z736⟩,⟨Z1742,Z5794,Z1742,Z1742⟩,⟨(R Z2381 u78 78),Z7032,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3325,(R (R Z7711 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R Z5151 u78 78),Z1029,Z1029⟩,⟨Z1976,Z6384,Z1976,Z1976⟩,⟨(R u120 Z2659 120),Z7251,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z277,(R Z4166 u78 78),Z277,Z277⟩,⟨(R u24 (R u23 Z1202 23) 24),Z5287,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u120 Z2089 120),Z6779,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2878 120),(R Z7364 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4604,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1518 93),(R (R Z5681 u27 27) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2270 107),(R Z6923 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,(R (R Z7530 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4846 u27 27) u91 91),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1782,Z5852,Z1782,Z1782⟩,⟨(R Z2482 u128 128),(R Z7065 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3452,(R (R Z7731 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨(R u24 Z1097 24),(R Z5172 u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1994,Z6586,Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z7283,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z320 23),Z4234,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1310 26),(R (R Z5355 u27 27) u91 91),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2177,Z6813,Z2177,Z2177⟩,⟨(R u26 Z2950 26),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u76 Z599 76),Z4690,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5701 u27 27) u91 91),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2313 109),Z6954,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3176,Z7586,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4881,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,Z6044,Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z7146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3517,Z7760,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7797,(R u65 Z25 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z5078 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1888,(R (R Z6230 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z7192,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3880,Z190,Z190⟩,⟨Z1127,Z5206,Z1127,Z1127⟩,⟨Z2046,Z6726,Z2046,Z2046⟩,⟨(R u120 Z2764 120),(R Z7311 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z366,(R (R Z4488 u27 27) u91 91),Z366,Z366⟩,⟨(R u26 Z1424 26),Z5410,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2219 43),Z6876,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2999,Z7447,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z659 109),(R Z4765 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5773,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u45 Z2334 45),Z7005,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1004,Z1004⟩,⟨Z1959,Z6300,Z1959,Z1959⟩,⟨(R u113 Z2613 113),Z7223,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z4032,Z256,Z256⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5269,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2077,(R Z6764 u16 16),Z2077,Z2077⟩,⟨Z2804,(R Z7347 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z403 u88 88),Z4568,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u93 Z1500 93),(R (R Z5664 u27 27) u91 91),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2237 107),Z6904,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3080,(R (R Z7485 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z749 u16 16),Z4798,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,Z5805,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7037 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3353,Z7716,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),(R Z5156 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1982,(R (R Z6448 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2663,(R (R Z7256 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z289,(R Z4184 u78 78),Z289,Z289⟩,⟨(R u24 (R u23 Z1207 23) 24),Z5295,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2093,Z6788,Z2093,Z2093⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7368 u16 16),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4624,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1532 26),(R (R Z5686 u27 27) u91 91),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2274 107),(R Z6928 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3117 45),Z7547,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z813,Z4860,Z813,Z813⟩,⟨(R u107 Z1815 107),Z5866,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2486 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3458,Z7736,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z1101,(R Z5177 u78 78),Z1101,Z1101⟩,⟨Z2006,(R (R Z6628 u64 64) u128 128),Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z4252,Z335,Z335⟩,⟨(R u26 Z1314 26),(R (R Z5360 u27 27) u91 91),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2197,Z6835,Z2197,Z2197⟩,⟨(R u26 Z2961 26),Z7406,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u76 Z605 76),Z4703,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1582,Z5753,Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6962,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),Z7595,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,Z4892,Z906,Z906⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,⟨(R u113 Z2518 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,(R (R Z7768 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7826 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z992,(R Z5082 u78 78),Z992,Z992⟩,⟨Z1913,(R Z6252 u16 16),Z1913,Z1913⟩,⟨(R u113 Z2555 113),Z7196,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,Z5217,Z1131,Z1131⟩,⟨Z2050,Z6733,Z2050,Z2050⟩,⟨(R u120 Z2772 120),(R Z7318 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z380,(R (R Z4496 u27 27) u91 91),Z380,Z380⟩,⟨(R u76 Z1456 76),(R (R Z5445 u27 27) u91 91),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2224 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),Z7451,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z688,Z4769,Z688,Z688⟩,⟨(R (R Z1677 u88 88) u128 128),Z5778,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u45 Z2338 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z7691,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1966,Z6320,Z1966,Z1966⟩,⟨Z2626,Z7239,Z2626,Z2626⟩⟩,⟨⟨Z267,(R Z4132 u78 78),Z267,Z267⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5274,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u120 Z2081 120),(R Z6769 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2818 120),(R Z7353 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4580,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1507 93),(R (R Z5669 u27 27) u91 91),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2241 107),Z6910,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3094,(R (R Z7500 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z753,Z4808,Z753,Z753⟩,⟨Z1772,Z5830,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7051,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3373,(R (R Z7722 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),(R Z5162 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1986,Z6518,Z1986,Z1986⟩,⟨Z2669,(R (R Z7264 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z296,Z4214,Z296,Z296⟩,⟨(R u24 Z1215 24),Z5302,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6796,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7379 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4644,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u26 Z1536 26),(R (R Z5691 u27 27) u91 91),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6935,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u109 Z3139 109),Z7559,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z823,Z4866,Z823,Z823⟩,⟨(R u107 Z1828 107),Z5972,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),Z7124,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7743,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3860,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1105,(R Z5185 u78 78),Z1105,Z1105⟩,⟨Z2020,(R (R Z6688 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R Z7297 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,Z4336,Z348,Z348⟩,⟨(R u26 Z1318 26),Z5374,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2201,Z6839,Z2201,Z2201⟩,⟨Z2975,Z7414,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z609 76),Z4726,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1608,Z5758,Z1608,Z1608⟩,⟨(R u109 Z2322 109),Z6982,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3193,Z7607,Z3193,Z3193⟩⟩,⟨⟨(R Z930 u90 90),(R Z5057 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1874,(R (R Z6098 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u49 Z2523 49),(R Z7173 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3569,(R (R Z7775 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7782,(R u1 Z18 1)⟩,⟨Z936,(R Z5066 u78 78),Z936,Z936⟩,⟨Z1879,Z6162,Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R Z7179 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u24 Z1110 24),(R (R Z5196 u27 27) u91 91),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2029,(R (R Z6712 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2743,(R Z7302 u16 16),Z2743,Z2743⟩⟩,⟨⟨Z353,(R (R Z4474 u27 27) u91 91),Z353,Z353⟩,⟨(R u26 Z1323 26),Z5380,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2206,Z6849,Z2206,Z2206⟩,⟨Z2989,Z7435,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z614 76),(R Z4753 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u24 Z1630 24),Z5765,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2327 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3205 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7841 u64 64) u128 128),Z35⟩,⟨Z997,(R (R (R Z5090 u27 27) u78 78) u91 91),Z997,Z997⟩,⟨(R u109 Z1931 109),(R Z6278 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2576 49),Z7205,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R (R Z5251 u27 27) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2058,(R (R Z6747 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2777,(R Z7326 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z388,(R (R Z4510 u27 27) u91 91),Z388,Z388⟩,⟨(R u93 Z1493 93),(R (R Z5451 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2229 107),Z6894,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,(R (R Z7460 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z696,Z4781,Z696,Z696⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5787,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3262 u128 128),Z7703,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5148 u78 78),Z1023,Z1023⟩,⟨Z1972,Z6340,Z1972,Z1972⟩,⟨(R Z2651 u56 56),(R (R Z7247 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z272,(R Z4156 u78 78),Z272,Z272⟩,⟨(R u23 Z1159 23),Z5282,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2086,(R Z6775 u16 16),Z2086,Z2086⟩,⟨(R u120 Z2867 120),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u26 Z476 26),Z4592,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1515 93),(R (R Z5677 u27 27) u91 91),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u43 Z2248 43),(R Z6917 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3102,Z7522,Z3102,Z3102⟩⟩,⟨⟨Z775,(R (R Z4842 u27 27) u91 91),Z775,Z775⟩,⟨Z1779,Z5841,Z1779,Z1779⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7057 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,Z7727,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),(R Z5169 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1991,Z6554,Z1991,Z1991⟩,⟨Z2674,(R (R Z7277 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u23 Z308 23),Z4226,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5315 u27 27) u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2155,Z6810,Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z7390 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4676,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1549 93),(R (R Z5697 u27 27) u91 91),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2310 45),Z6944,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7581,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4875,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z6034,Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z7138,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7754,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R Z7793 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z5071 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1885,Z6216,Z1885,Z1885⟩,⟨(R u49 Z2532 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3876,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨Z2041,Z6717,Z2041,Z2041⟩,⟨(R Z2760 u56 56),(R Z7307 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z360,(R (R Z4482 u27 27) u91 91),Z360,Z360⟩,⟨(R u26 Z1327 26),Z5397,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2214 43),Z6863,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2996 u90 90),(R (R Z7443 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z618,(R Z4760 u78 78),Z618,Z618⟩,⟨Z1654,Z5769,Z1654,Z1654⟩,⟨(R u45 Z2331 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z7625,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R (R Z7851 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),(R Z5097 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1949,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z7217,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨Z1146,(R (R Z5256 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2067,Z6760,Z2067,Z2067⟩,⟨Z2785,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z397,Z4560,Z397,Z397⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2234 107),Z6898,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3076,(R (R Z7478 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z746 u16 16),Z4794,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,Z5799,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,Z7712,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5152 u78 78),Z1030,Z1030⟩,⟨Z1979,(R (R Z6398 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u120 Z2660 120),Z7252,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z283,(R Z4168 u78 78),Z283,Z283⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5289,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2090,Z6782,Z2090,Z2090⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7365 u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),Z4612,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1519,(R (R Z5682 u27 27) u91 91),Z1519,Z1519⟩,⟨(R u107 Z2271 107),(R Z6924 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3108 45),Z7534,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4847 u27 27) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1784,Z5854,Z1784,Z1784⟩,⟨Z2483,(R Z7066 u16 16),Z2483,Z2483⟩,⟨Z3454,(R (R Z7732 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,⟨(R u24 Z1098 24),(R Z5173 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1995,(R (R Z6598 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u49 Z2694 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,Z4246,Z328,Z328⟩,⟨(R u26 Z1311 26),(R (R Z5356 u27 27) u91 91),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2178,(R (R Z6817 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2952,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z602 76),Z4692,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1572,(R (R Z5705 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4882,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,Z6046,Z1861,Z1861⟩,⟨(R u113 Z2515 113),Z7147,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3521,Z7764,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7814 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z989,(R Z5079 u78 78),Z989,Z989⟩,⟨Z1889,(R (R Z6232 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z7193,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1128,(R (R Z5210 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2047,(R (R Z6730 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2768,(R Z7314 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4490 u27 27) u91 91),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1426 26),Z5411,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2221 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3005 43),Z7448,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4766 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1674 u128 128),Z5774,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u45 Z2335 45),Z7007,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1005,Z1005⟩,⟨Z1962,Z6314,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z7225,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z4048,Z261,Z261⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5270,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u120 Z2078 120),(R Z6765 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u23 Z2807 23),(R Z7348 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z404 u88 88),Z4570,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1501 93),(R (R Z5665 u27 27) u91 91),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2238 107),Z6906,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3082,(R (R Z7487 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z750,(R (R Z4801 u27 27) u91 91),Z750,Z750⟩,⟨Z1769,Z5810,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7043,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3357,(R (R Z7717 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),(R Z5157 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1983,Z6502,Z1983,Z1983⟩,⟨(R u120 Z2665 120),Z7259,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z292,(R Z4188 u78 78),Z292,Z292⟩,⟨(R u24 (R u23 Z1209 23) 24),Z5296,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u120 Z2094 120),(R (R Z6792 u64 64) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4628,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1533,(R (R Z5687 u27 27) u91 91),Z1533,Z1533⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6930 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u45 Z3119 45),(R (R Z7551 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z820 76),Z4861,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u107 Z1818 107),Z5868,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),Z7102,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7737,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3854,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1102,(R Z5178 u78 78),Z1102,Z1102⟩,⟨Z2008,(R (R Z6652 u64 64) u128 128),Z2008,Z2008⟩,⟨(R u113 Z2714 113),(R Z7293 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,(R (R Z4266 u27 27) u91 91),Z341,Z341⟩,⟨(R u26 Z1315 26),(R (R Z5361 u27 27) u91 91),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2198,Z6836,Z2198,Z2198⟩,⟨(R u26 Z2962 26),(R (R Z7410 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u76 Z606 76),Z4704,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u23 Z1592 23),Z5754,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2319 109),Z6964,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3184 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z921,Z4896,Z921,Z921⟩,⟨Z1869,Z6070,Z1869,Z1869⟩,⟨(R u113 Z2519 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,Z7769,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7829 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z993,(R Z5083 u78 78),Z993,Z993⟩,⟨(R u109 Z1918 109),(R Z6256 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2556 113),Z7198,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1138,Z5221,Z1138,Z1138⟩,⟨Z2051,Z6735,Z2051,Z2051⟩,⟨(R u120 Z2773 120),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z381,(R (R Z4502 u27 27) u91 91),Z381,Z381⟩,⟨Z1457,(R (R Z5446 u27 27) u91 91),Z1457,Z1457⟩,⟨(R u43 Z2225 43),(R Z6885 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4772 u27 27) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1678,Z5780,Z1678,Z1678⟩,⟨(R u45 Z2339 45),Z7016,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3255,Z7692,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1009,Z1009⟩,⟨Z1967,Z6332,Z1967,Z1967⟩,⟨Z2628,Z7241,Z2628,Z2628⟩⟩,⟨⟨Z268,(R (R (R Z4142 u27 27) u78 78) u91 91),Z268,Z268⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5275,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2082,(R Z6770 u16 16),Z2082,Z2082⟩,⟨(R u120 Z2819 120),(R Z7354 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4582,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1509 93),(R (R Z5670 u27 27) u91 91),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2243 43),Z6912,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3098,Z7512,Z3098,Z3098⟩⟩,⟨⟨Z758,Z4810,Z758,Z758⟩,⟨Z1774,Z5831,Z1774,Z1774⟩,⟨Z2435,(R (R Z7052 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3375,Z7723,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1067 u29 29),(R Z5163 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1987,Z6520,Z1987,Z1987⟩,⟨Z2670,Z7270,Z2670,Z2670⟩⟩,⟨⟨(R Z297 u78 78),Z4216,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1218 24),Z5306,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4648,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1537 26),(R (R Z5692 u27 27) u91 91),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2299 45),Z6936,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7560 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z827 u78 78),Z4867,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1833,Z5976,Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R (R Z7747 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R u24 Z1106 24),(R Z5186 u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2021,Z6694,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R Z7298 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4340,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1319 26),Z5375,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2202,Z6843,Z2202,Z2202⟩,⟨Z2978,Z7415,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z610 76),Z4728,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u93 Z1614 93),Z5759,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2323 109),Z6985,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3201,Z7608,Z3201,Z3201⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1875,(R (R Z6100 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u49 Z2524 49),(R Z7174 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3570,Z7776,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37405 ok37405)
