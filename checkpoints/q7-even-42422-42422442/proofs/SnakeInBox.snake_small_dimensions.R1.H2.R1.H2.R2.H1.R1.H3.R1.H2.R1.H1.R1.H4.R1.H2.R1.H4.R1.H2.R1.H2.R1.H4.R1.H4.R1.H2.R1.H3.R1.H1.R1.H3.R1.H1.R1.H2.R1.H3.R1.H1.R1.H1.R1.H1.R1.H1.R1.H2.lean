import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 286748) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 8265006128515753967656) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1071979319612260414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 114361826410544) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 92918464454789) (lf 864774701003046936) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176328683662) (lf 123159127523406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 2023575) (lf 10737877004) (lf 2023575) (lf 2023575)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 9297969744653746339864) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 950340894765252622) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 801722105317441556) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 1302683) (lf 1008911876090232860) (lf 1302683) (lf 1302683)) (node (lf 57729259970569) (lf 950357389050527782) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 6567788577942053109796) (lf 7449960491) (lf 7449960491)) (lf 3375457))) (node (node (node (lf 873778601320824964) (lf 13087604776) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57728186064937) (lf 16107536496) (lf 57728186064937) (lf 57728186064937)) (node (lf 123709085573265) (lf 6051171642093026263048) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255348851) (lf 97864319959090) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403045515) (lf 1134999474738790440) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 7600977398250670227520) (lf 1482805) (lf 1482805)) (node (lf 1810587) (lf 97860293378060) (lf 1810587) (lf 1810587)) (lf 2072769)) (node (node (lf 99516071190675) (lf 7600977376260437671960) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223028280) (lf 950357387842568212) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 882795697656070180) (lf 15638241445) (lf 15638241445)) (lf 3309873)) (node (node (lf 8191210140627843104910) (lf 1080987063388209180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1044949476249731208) (lf 950373881993625642) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429734148749317144652) (lf 7231925407792333471780) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 14227767331) (lf 13221666949) (lf 13221666949)) (node (lf 1342130965958639626) (lf 131953475846196) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (node (lf 2023667) (lf 114356994572344) (lf 2023667) (lf 2023667))) (node (node (lf 1215988393071165446) (lf 900825488254632000) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 103366241173668) (lf 9372026969911710318676) (lf 103366241173668) (lf 103366241173668)) (node (lf 16980353229) (lf 7231871352502177021966) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 2080563219) (lf 1134993975837704220) (lf 2080563219) (lf 2080563219)) (node (lf 55531042086981) (lf 14161281080) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 114359947362352) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 1008911880453030032) (lf 105563719991326) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928551661581) (lf 122608164421682) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 8781532974780047196196) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 918839882200645667) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961380) (lf 131954281152576) (lf 129754989961380) (lf 129754989961380)) (node (lf 680007) (lf 882808890184990728) (lf 680007) (lf 680007)) (node (lf 2072827) (lf 1062977068025610344) (lf 2072827) (lf 2072827))) (node (node (lf 13892837519) (lf 7600770210677578252312) (lf 13892837519) (lf 13892837519)) (node (lf 16845791403) (lf 122608164077576) (lf 16845791403) (lf 16845791403)) (node (lf 15101304993) (lf 855771900063236116) (lf 15101304993) (lf 15101304993)) (lf 3490073)) (node (node (lf 84122774184073) (lf 918833285130780700) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172895966150788) (lf 1004400584444756004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 114361827065936) (lf 15638257865) (lf 15638257865)) (lf 3408207)) (node (node (lf 99517413499013) (lf 7600977379558972555294) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472298815684) (lf 14160920632) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114718439) (lf 103365501911082) (lf 17114718439) (lf 17114718439)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 109964249595932) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 7822338313941447966760) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 1062977069569114216) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 12617416752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 92919001391241) (lf 1179676) (lf 92919001391241) (lf 92919001391241)) (node (lf 167133284016168) (lf 123159530176596) (lf 167133284016168) (lf 167133284016168)) (node (lf 5973385241) (lf 801730896981164044) (lf 5973385241) (lf 5973385241)) (lf 17114816759)) (node (node (lf 15944596496403) (lf 112160387203096) (lf 15944596496403) (lf 15944596496403)) (node (lf 174830805049374) (lf 950352989393338382) (lf 174830805049374) (lf 174830805049374)) (node (lf 7315726437) (lf 1062930883168108564) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 156132597514260) (lf 1135017065582231580) (lf 156132597514260) (lf 156132597514260)) (node (lf 99135754527527676485877768) (lf 122608164323366) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 116561320181844) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 954875282731991116) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724066449) (lf 6567707497755597504520) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415253) (lf 936846586813218866) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 909820593553129611) (lf 138550009004156) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 29140480991253) (lf 9371864829330008408128) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 114361826410508) (lf 1728715) (lf 1728715)) (lf 1144052859925168320)) (node (node (lf 117108257235077) (lf 9371900836136794882072) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559201) (lf 1044951121959649300) (lf 12953559201) (lf 12953559201)) (node (lf 1062977070777794724) (lf 91270202916902) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3227955)) (node (node (lf 106113677910169) (lf 1144052852273938460) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302214667) (lf 116009886187562) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 8781451909986754379812) (lf 139104127639725) (lf 139104127639725)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 15033172035) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7822284277342989189172) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 747672308692598792) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 1071986461069115448) (lf 17114783975) (lf 17114783975))) (node (node (lf 87420906365067) (lf 756688302966538264) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953542185) (lf 950340894362599432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 103363622928398) (lf 1040479) (lf 1040479)) (lf 3244301)) (node (node (lf 10268893319) (lf 918826688060915740) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 14966816928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 10738368560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 417827) (lf 116558836432926) (lf 417827) (lf 417827)) (node (lf 114912724082885) (lf 1062965522482430002) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 936839987327270950) (lf 69826572574827) (lf 69826572574827)) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 918844288233209928) (lf 40133852209159) (lf 40133852209159)) (node (lf 12819193999) (lf 116561655005256) (lf 12819193999) (lf 12819193999)) (node (lf 974919) (lf 1071960074534895624) (lf 974919) (lf 974919)) (node (lf 2056435) (lf 8707908152260916215888) (lf 2056435) (lf 2056435))) (node (node (lf 114909770817679) (lf 92369177608216) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004373065121946) (lf 1071972718918615048) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 876645) (lf 87970863284244) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 87971199107220) (lf 1144013269854748700) (lf 87971199107220) (lf 87971199107220)) (node (lf 5302181895) (lf 122608164306980) (lf 5302181895) (lf 5302181895)) (node (lf 15638241481) (lf 12617777268) (lf 15638241481) (lf 15638241481)) (lf 3375445)) (node (node (lf 1026919682362613892) (lf 9298167906335885885470) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100948774286038799349235726) (lf 116012436914256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 936852087995236394) (lf 1974385) (lf 1974385)) (lf 1597584)))) (node (node (node (node (lf 1204357) (lf 131954482479132) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 12081004596) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 130856044626030) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074449) (lf 1062963868517138480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7379454313395251101828) (lf 10604380190) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1378164161628233762) (lf 131956428636256) (lf 1378164161628233762) (lf 1378164161628233762)) (node (lf 1007691) (lf 1071946878649925644) (lf 1007691) (lf 1007691)) (lf 140204310388927)) (node (node (lf 29139004497941) (lf 131951596797976) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564831) (lf 122605076414478) (lf 1564831) (lf 1564831)) (node (lf 7852630117) (lf 882786898610257940) (lf 7852630117) (lf 7852630117)) (lf 3195179)) (node (node (lf 10551960965571011592206) (lf 1135019264605519900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035269) (lf 1062965521677123622) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 103365099257892) (lf 16040943819) (lf 16040943819)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 12080144436) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580068) (lf 1144030865128407124) (lf 127554691580068) (lf 127554691580068)) (node (lf 132505178546321) (lf 103364831543304) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329169461) (lf 114361826410552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797112474035109892) (lf 13422952520) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864357) (lf 9371873836529263165504) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 738678309348737038) (lf 1663131) (lf 1663131)) (lf 3252619)) (node (node (lf 954846693886673028) (lf 9298239960631389061144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 93469226172458) (lf 7047274567) (lf 7047274567)) (lf 3244351)) (node (node (lf 123708011454623) (lf 8264898036627138740254) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758980235) (lf 14965735472) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 1044925280483213348) (lf 132507057627309) (lf 132507057627309)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 9371900851529957670964) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308434414017740820) (lf 103363220209672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523849851) (lf 1044942878306795588) (lf 8523849851) (lf 8523849851))) (node (node (lf 9731956871) (lf 927825091356753944) (lf 9731956871) (lf 9731956871)) (node (lf 1405154423310975000) (lf 950350789967396872) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2089183) (lf 8781532962685419290638) (lf 2089183) (lf 2089183)) (lf 3244303)) (node (node (lf 1253401) (lf 1134999473395925020) (lf 1253401) (lf 1253401)) (node (lf 125908377215173) (lf 129756533358700) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040680) (lf 107762877497400) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408201)) (node (node (lf 10773348921001831055364) (lf 139648580960286) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323589) (lf 14161510456) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 103365233541158) (lf 132507192090831) (lf 132507192090831)) (lf 3391869))) (node (node (node (lf 9740205152083657170950) (lf 1080980471888609364) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583335) (lf 139651399532616) (lf 16040583335) (lf 16040583335)) (node (lf 1728711) (lf 103363622584332) (lf 1728711) (lf 1728711)) (lf 208915598884980)) (node (node (lf 114359947894926) (lf 11543969816) (lf 114359947894926) (lf 114359947894926)) (node (lf 12953559213) (lf 116009885581324) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 738671710534139924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1269787) (lf 13825064988) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 1044951123033391140) (lf 15503843527) (lf 15503843527)) (node (lf 132506789159081) (lf 1062957274937262148) (lf 132506789159081) (lf 132506789159081)) (lf 3490133)) (node (node (lf 1324114368224616482) (lf 112161460944936) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 131405666967751) (lf 129757338894444) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913489) (lf 12616925232) (lf 62129856913489) (lf 62129856913489)) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 139651063988252) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 13691617356) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085573325) (lf 74770012012552) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177937) (lf 1071986461069115440) (lf 16175177937) (lf 16175177937))) (node (node (lf 2885787659) (lf 1080950781652107294) (lf 2885787659) (lf 2885787659)) (node (lf 16308936883) (lf 139654083887216) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 12616859660) (lf 1827037) (lf 1827037)) (lf 2089185)) (node (node (lf 46731190509573) (lf 7600923333064909127704) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581121) (lf 950349691261059092) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 90170691289124) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 88521357582479) (lf 1144027563506122780) (lf 88521357582479) (lf 88521357582479)) (node (lf 1044949476249747652) (lf 950357389318963242) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 90167738499108) (lf 1941613) (lf 1941613)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 8855446076609772716176) (lf 6125057697579801018376) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023543) (lf 12617416760) (lf 2023543) (lf 2023543))) (node (node (lf 1207006483456303108) (lf 15033565280) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 103915996995733) (lf 8855446071655795523656) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101305037) (lf 7231862345302922264590) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 1237015) (lf 900806791724777500) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 122606956314666) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 855777398426681386) (lf 16040927463) (lf 16040927463)) (lf 3440961)) (node (node (lf 864779649745617040) (lf 7379508364282998194206) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1679437) (lf 129756532932656) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 936852087592583204) (lf 139104127393965) (lf 139104127393965)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 17046683683) (lf 10134610055) (lf 10134610055)) (node (lf 103365704237220) (lf 112163071557696) (lf 103365704237220) (lf 103365704237220)) (node (lf 117112082825364) (lf 1071931485487235080) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523833451) (lf 1044949475376562256) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671480971) (lf 6198817661073102192664) (lf 10671480971) (lf 10671480971)) (node (lf 12685041819) (lf 950357387037261832) (lf 12685041819) (lf 12685041819)) (node (lf 1585320401457315920) (lf 87970862727188) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277077)) (node (node (lf 10330573028832560988180) (lf 113261241024540) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670172896167502018) (lf 1004393987374891044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960214593576) (lf 130852622024760) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375437)) (node (node (lf 95119098552453) (lf 8265006123018195828766) (lf 95119098552453) (lf 95119098552453)) (node (lf 990906280989769924) (lf 127557509644344) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485263) (lf 936852087726800934) (lf 140203773485263) (lf 140203773485263)) (lf 3539325))) (node (node (node (lf 110510650499207) (lf 1135030264486920288) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782310) (lf 131955086458956) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023647) (lf 81367618715660) (lf 2023647) (lf 2023647)) (lf 16980484317)) (node (node (lf 3422724115) (lf 1080958478770372632) (lf 3422724115) (lf 3422724115)) (node (lf 106115557138605) (lf 14161510412) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876163) (lf 801722100888240148) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 2080595987) (lf 16912449564) (lf 2080595987) (lf 2080595987)) (node (lf 1646665) (lf 116009483534372) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 127554087190632) (lf 7449976939) (lf 7449976939)) (lf 3391835)) (node (node (lf 15503515783) (lf 131952670539816) (lf 15503515783) (lf 15503515783)) (node (lf 8781650092566125297862) (lf 14966816884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 129749620293680) (lf 62129722695729) (lf 62129722695729)) (lf 1080971123154092056))))) (node (node (node (node (node (lf 90117) (lf 548892) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 8855301938875533361192) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1062965523690389572) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 127555966140464) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 110510650499205) (lf 86871082516508) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446953) (lf 131955220676686) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568218308758) (lf 129753110380556) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 9371756720948718764056) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 122606285078542) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 103364025581588) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 1269907) (lf 1080969471201902620) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 116009617260582) (lf 57729796874249) (lf 57729796874249)) (node (lf 8255266859) (lf 747687701855387684) (lf 8255266859) (lf 8255266859)) (lf 3408225))) (node (node (node (lf 1089541) (lf 878307491728326696) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 16912842876) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178595473) (lf 6124958618387998687240) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 103366039339058) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 1409168) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 7822338327135587500096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827019) (lf 97864319909900) (lf 1827019) (lf 1827019)) (lf 1974497)) (node (node (lf 117108257235091) (lf 7822338305145354944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028272) (lf 116008409301012) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 1044925284241702948) (lf 15906676933) (lf 15906676933)) (lf 3326257)) (node (node (lf 8191210140627843072142) (lf 1135030259721961500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663051) (lf 1044951123436044330) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 7674647265562168016932) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (node (lf 1417387) (lf 138550545711156) (lf 1417387) (lf 1417387)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 2089207) (lf 1062977062656868408) (lf 2089207) (lf 2089207))) (node (node (lf 1216014781350232070) (lf 1008911879311720512) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103366241173652) (lf 9372081013107238862932) (lf 103366241173652) (lf 103366241173652)) (node (lf 1135030266232471756) (lf 7010528438015769264142) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326217)) (node (node (lf 2080563207) (lf 1144001175226662940) (lf 2080563207) (lf 2080563207)) (node (lf 46734412128261) (lf 14966587448) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 127554087092272) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 303139) (lf 109961766567966) (lf 303139) (lf 303139)) (node (lf 12249124497688531386436) (lf 950367285460631602) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9298226494919463764140) (lf 8781587017975575740452) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 918839882200670272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819194023) (lf 138551351017536) (lf 12819194023) (lf 12819194023)) (node (lf 974931) (lf 936852085713534984) (lf 974931) (lf 974931)) (node (lf 17114816755) (lf 1071984267280367720) (lf 17114816755) (lf 17114816755))) (node (node (lf 7600770206283894702214) (lf 8855148807692109463576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855787295240175770) (lf 950367282642059272) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101206689) (lf 882793497827508244) (lf 15101206689) (lf 15101206689)) (lf 3375389)) (node (node (lf 88520954929289) (lf 927840484519739420) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630279) (lf 116009483042852) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 127555966599272) (lf 15638257833) (lf 15638257833)) (lf 3440975)) (node (node (lf 125906229502117) (lf 8855364983772758523934) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 116011228954686) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 801734195918815274) (lf 16040911055) (lf 16040911055)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286593564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 9371900844932887904296) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 1071984268823871592) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194349) (lf 936856480001851440) (lf 16175194349) (lf 16175194349))) (node (node (lf 110511187435657) (lf 109960827043868) (lf 110511187435657) (lf 110511187435657)) (node (lf 167133284139057) (lf 131955623329876) (lf 167133284139057) (lf 167133284139057)) (node (lf 6510288969) (lf 882795691481792524) (lf 6510288969) (lf 6510288969)) (lf 17114816751)) (node (node (lf 29139004465171) (lf 113259898847256) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581247) (lf 122605076348942) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 81371645542420) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 156132597514252) (lf 1144024264971190300) (lf 156132597514252) (lf 156132597514252)) (node (lf 99135754527527676485861384) (lf 950363986120392742) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 747687705881919524) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 131954482970736) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 1080976072298594380) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085556881) (lf 666607515399782408) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329415221) (lf 1062947376379822130) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42333143932939) (lf 139649520631934) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412517) (lf 7822347334334842257472) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 127555966140428) (lf 2056403) (lf 2056403)) (lf 3162371)) (node (node (lf 117110136316053) (lf 8855446045267516456984) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115624304800) (lf 1062965520469164052) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 103365234393126) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 123705863954585) (lf 92369580261406) (lf 123705863954585) (lf 123705863954585)) (node (lf 99740291179273090748661770) (lf 116010422517808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 801730901410463780) (lf 130307900154029) (lf 130307900154029)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 9371846808334429126708) (lf 15772000427) (lf 15772000427)) (node (lf 12544308436063486623812) (lf 846767998537875464) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023657) (lf 129750157590584) (lf 2023657) (lf 2023657))) (node (node (lf 9731956875) (lf 10200776728) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542169) (lf 116009215262728) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 936852086116188174) (lf 778271) (lf 778271)) (lf 3293453)) (node (node (lf 10671546515) (lf 927833887449874460) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 122608298491966) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 97867272749106) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 1351717) (lf 123155906297886) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 1071972721737187378) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574823) (lf 1044926379994775590) (lf 69826572574823) (lf 69826572574823)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 927851487487967304) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583339) (lf 123158724870216) (lf 16040583339) (lf 16040583339)) (node (lf 581655) (lf 738668406630367244) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 8781695128555888640080) (lf 2056427) (lf 2056427))) (node (node (lf 114909770817673) (lf 7084306412609045069848) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126003272882405530) (lf 116007604486152) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 876647) (lf 6567779561946705330196) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 84122707067016) (lf 12885426204) (lf 84122707067016) (lf 84122707067016)) (node (lf 13893181639) (lf 950363985986175012) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 936853186835775550) (lf 15638241449) (lf 15638241449)) (lf 3391829)) (node (node (lf 1026919682631049348) (lf 11544100904) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100949364644900102929465358) (lf 127557510332520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 1044938479052324906) (lf 62129856946281) (lf 62129856946281)) (lf 107212584484888)))) (node (node (node (node (lf 1597573) (lf 138546786885660) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 1144013272942362676) (lf 31339370061861) (lf 31339370061861)) (node (lf 62127843418185) (lf 639585914816921608) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 1071971067906097200) (lf 16175194321) (lf 16175194321))) (node (node (lf 7379454317793297612932) (lf 864777999537930270) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289920812058490978322) (lf 138553498501216) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 614427) (lf 90167738400780) (lf 614427) (lf 614427)) (lf 9408965512754617893054)) (node (node (lf 46731190542357) (lf 138548666662936) (lf 46731190542357) (lf 46731190542357)) (node (lf 2089151) (lf 116011094360078) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 936830094138802196) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 10551960982613777399830) (lf 1144026463994478620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455598217) (lf 1071972720931880998) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 936838887815643172) (lf 16040943787) (lf 16040943787)) (lf 3228003))) (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1080987067414872160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353681) (lf 882793497022201864) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936101522781798452) (lf 127555966140472) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1207006482449645572) (lf 13691387980) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64325255864341) (lf 8265096213702441074752) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056347) (lf 1071944681774759950) (lf 2056347) (lf 2056347)) (lf 3285391)) (node (node (lf 954862087250813074) (lf 9372080980121890029592) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1630403) (lf 116009618112550) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 801734202898137130) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 106113677861009) (lf 11544018974) (lf 106113677861009) (lf 106113677861009)) (node (lf 15772278987) (lf 14161510448) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 1062939679261130788) (lf 139104127590605) (lf 139104127590605)) (lf 3408241))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 8855446060660679245876) (lf 130303739125925) (lf 130303739125925)) (node (lf 120960574963908) (lf 882780298319101960) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389615731) (lf 1062957276816310340) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671497359) (lf 954846689523630104) (lf 10671497359) (lf 10671497359)) (node (lf 12819341491) (lf 950352988990685192) (lf 12819341491) (lf 12819341491)) (node (lf 1826975) (lf 8781695092272004923406) (lf 1826975) (lf 1826975)) (lf 3293455)) (node (node (lf 31337759285257) (lf 1144006672784883740) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111478853765) (lf 130856850292846) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 114359947362360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424585)) (node (node (lf 88255274414891845003001860) (lf 7527136360068471586846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960662733) (lf 14966816824) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194347) (lf 936839987327336486) (lf 16175194347) (lf 16175194347)) (lf 3416479))) (node (node (node (lf 9740205152083657170948) (lf 1144030866671910996) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040386703) (lf 113263388508236) (lf 16040386703) (lf 16040386703)) (node (lf 2023635) (lf 1071934784021839884) (lf 2023635) (lf 2023635)) (lf 208915598884972)) (node (node (lf 936836693155233928) (lf 918828892184739864) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685058221) (lf 14965669900) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 6567806583544469602324) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 2080612379) (lf 14227767324) (lf 2080612379) (lf 2080612379)) (node (lf 13893165191) (lf 1044957720103157796) (lf 13893165191) (lf 13893165191)) (node (lf 15638012073) (lf 1062963872007028816) (lf 15638012073) (lf 15638012073)) (lf 3359063)) (node (node (lf 10847144904496058220550) (lf 113260972589096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967695) (lf 130856045215854) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 107756703383600) (lf 62129856913457) (lf 62129856913457)) (lf 878307490654584856)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 13825835086) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858316945) (lf 74770548883464) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175145169) (lf 103366038847538) (lf 16175145169) (lf 16175145169))) (node (node (lf 5033271307) (lf 810740301567524904) (lf 5033271307) (lf 5033271307)) (node (lf 133602810945683) (lf 139654889193596) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810643) (lf 107756703318028) (lf 1810643) (lf 1810643)) (lf 2089153)) (node (node (lf 46732801187861) (lf 7822284261949826400280) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356228145) (lf 950350790772703252) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 90170691354660) (lf 6778560549) (lf 6778560549)) (lf 3178801)) (node (node (lf 105014166282383) (lf 1080980466318344220) (lf 105014166282383) (lf 105014166282383)) (node (lf 936859236700815496) (lf 116009885696042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930661) (lf 801730897383931940) (lf 68727060930661) (lf 68727060930661)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (node (lf 163830118498314) (lf 113261777895476) (lf 163830118498314) (lf 163830118498314)) (node (lf 696403) (lf 738665108900970504) (lf 696403) (lf 696403)) (node (lf 8523800691) (lf 107759924707384) (lf 8523800691) (lf 8523800691))) (node (node (lf 1171471) (lf 16107307120) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9298167929425630068808) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980386013) (lf 7674584203072756809742) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 1677910035) (lf 918821190502694940) (lf 1677910035) (lf 1677910035)) (node (lf 55530505183301) (lf 14161281072) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577798375) (lf 93469226729514) (lf 16577798375) (lf 16577798375)) (lf 3473729)) (node (node (lf 1008894837821472912) (lf 7527082316872943042590) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551710733) (lf 14966226992) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 1044938478649671716) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 113262583201856) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 729159) (lf 801715508247674888) (lf 729159) (lf 729159)) (node (lf 13946306041455445950570) (lf 1062963873886077008) (lf 13946306041455445950570) (lf 13946306041455445950570))) (node (node (lf 13892706443) (lf 86871619387416) (lf 13892706443) (lf 13892706443)) (node (lf 16845873331) (lf 116007603994632) (lf 16845873331) (lf 16845873331)) (node (lf 193520556818520) (lf 801728704534691860) (lf 193520556818520) (lf 193520556818520)) (lf 3375385)) (node (node (lf 10330573028832560988168) (lf 131952938975260) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7822338331541218279556) (lf 950352990869733412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145191) (lf 10738368568) (lf 16175145191) (lf 16175145191)) (lf 3391821)) (node (node (lf 125905692598437) (lf 9298023791147809767454) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062963875027697860) (lf 127558314950712) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718443) (lf 1044938478783889446) (lf 17114718443) (lf 17114718443)) (lf 3359103))) (node (node (node (lf 92919001325703) (lf 1135039060579942512) (lf 92919001325703) (lf 92919001325703)) (node (lf 130853293572238) (lf 138552156323916) (lf 130853293572238) (lf 130853293572238)) (node (lf 1826967) (lf 81371645247500) (lf 1826967) (lf 1826967)) (lf 16980484285)) (node (node (lf 82814444134824463330082835) (lf 98966247473176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 139101174472885) (lf 14966816780) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925351) (lf 81371645476884) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 2080595979) (lf 17046683676) (lf 2080595979) (lf 2080595979)) (node (lf 40136939708425) (lf 122606553301028) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 1071986464424575084) (lf 7315742795) (lf 7315742795)) (lf 3490139)) (node (node (lf 126455112851590) (lf 138549740404776) (lf 126455112851590) (lf 126455112851590)) (node (lf 8191291231262545068174) (lf 1004417078864248894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 130849266139184) (lf 62129722499121) (lf 62129722499121)) (lf 1144021517937393688))))) (node (node (node (node (node (lf 90119) (lf 1597468) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 9298023796645367906344) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523156041) (lf 1044951125986181200) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488242360368) (lf 129754989428784) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 92919001325701) (lf 92368640737308) (lf 92919001325701) (lf 92919001325701)) (node (lf 167130062790696) (lf 138552290541646) (lf 167130062790696) (lf 167130062790696)) (node (lf 6510288981) (lf 10738368524) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 174826644299806) (lf 950349690858405902) (lf 174826644299806) (lf 174826644299806)) (node (lf 1990851) (lf 882786895388934164) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 1269899) (lf 1135012667535654940) (lf 1269899) (lf 1269899)) (node (lf 99135754527527676485877828) (lf 122606687027238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7181262891) (lf 846768000416923684) (lf 7181262891) (lf 7181262891)) (lf 3440993))) (node (node (node (lf 872488965) (lf 1597612) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 17047060606) (lf 57728185999369) (lf 57728185999369)) (node (lf 123709085556937) (lf 846754804398145544) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 855781793520402482) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 123156846215264) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 8265060184905422045248) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056415) (lf 7785086988) (lf 2056415) (lf 2056415)) (lf 1974465)) (node (node (lf 117110136283283) (lf 8265060162915189489688) (lf 117110136283283) (lf 117110136283283)) (node (lf 1441187619047669808) (lf 116011094409236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1071946882005975076) (lf 15906676901) (lf 15906676901)) (lf 3162419)) (node (node (lf 8191210140077751713934) (lf 1144037459110920220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302231115) (lf 1062965521945559082) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 8560090981101837107236) (lf 132507057873069) (lf 132507057873069)) (lf 3178861))) (node (node (node (lf 882795696851320965) (lf 14228676692) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 1728659) (lf 8781388844198808289288) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 1071984262045827128) (lf 2023655) (lf 2023655))) (node (node (lf 1216014782356905994) (lf 1080969473349779520) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 99517749035156) (lf 9298240000213807661152) (lf 99517749035156) (lf 99517749035156)) (node (lf 794719) (lf 103363622862862) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 10268893331) (lf 11274616860) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 12617777235) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 129753110380592) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 319523) (lf 112160789856286) (lf 319523) (lf 319523)) (node (lf 12249124497688531386380) (lf 950373882530496562) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007367613317292) (lf 936838890231824420) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3277175))) (node (node (node (lf 1122313) (lf 954870336271843392) (lf 1122313) (lf 1122313)) (node (lf 11476983951) (lf 139650862661696) (lf 11476983951) (lf 11476983951)) (node (lf 679959) (lf 1044938476770623496) (lf 679959) (lf 679959)) (node (lf 17114816747) (lf 1071986466303623276) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520417992841) (lf 9297870665461944008728) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126004373065187498) (lf 1044951121154342920) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1013431976714698912) (lf 1044923084413141012) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391773)) (node (node (lf 88520954912905) (lf 1008905279020367900) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302198343) (lf 122606552809508) (lf 5302198343) (lf 5302198343)) (node (lf 16175145189) (lf 129754989854828) (lf 16175145189) (lf 16175145189)) (lf 3457359)) (node (node (lf 810742502202318980) (lf 9298086841542593069086) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 61028331806735) (lf 122608298721342) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 801734199945347114) (lf 17114718415) (lf 17114718415)) (lf 1179683)))) (node (node (node (node (lf 1106053) (lf 112155286855708) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 8855446054063609479208) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 1071986467847127148) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 1044942872669356080) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 110512261177481) (lf 123154966773788) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369155863667154984) (lf 138552693194836) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 6510288921) (lf 936838887815544844) (lf 6510288921) (lf 6510288921)) (lf 17114783983)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953575583) (lf 950357387439915022) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1062952876085444628) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 156132597465100) (lf 927853678659469340) (lf 156132597465100) (lf 156132597465100)) (node (lf 128106595147973) (lf 950367284655325222) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 801730896981262372) (lf 15906726059) (lf 15906726059)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 138551552737404) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 1008919577772163150) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579089) (lf 666607519426314248) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727329300565) (lf 1071954575634579506) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 42333143932933) (lf 12080775220) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412501) (lf 8265069192104676802624) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 129754989428748) (lf 1728667) (lf 1728667)) (lf 3187075)) (node (node (lf 117110136283269) (lf 9298167903037351002136) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 1071972719723921428) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 936839992696242214) (lf 7449944167) (lf 7449944167)) (lf 3178809)) (node (node (lf 106113677910161) (lf 7084306415907579953182) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893214411) (lf 122607492284464) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823917) (lf 103365099323428) (lf 132507057823917) (lf 132507057823917)) (lf 3342701))) (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (node (lf 1400971) (lf 7600977391653600460852) (lf 1400971) (lf 1400971)) (node (lf 12544182333624451366932) (lf 8560036922513145774088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2015464) (lf 1062953978281427006) (lf 2015464) (lf 2015464))) (node (node (lf 113809185431691) (lf 864774695634042904) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638497305) (lf 950349690455752712) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 1044938477173276686) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 10671546503) (lf 954855485616750620) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 116011631378500) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273269289) (lf 97867273240626) (lf 57731273269289) (lf 57731273269289)) (lf 3342661)) (node (node (lf 10773132748219717271556) (lf 131951999451166) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130305886871749) (lf 116010423058482) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 801731996895559718) (lf 69826572574799) (lf 69826572574799)) (lf 3277179))) (node (node (node (lf 9740061028098481635332) (lf 927853686511222860) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040419471) (lf 131954818023496) (lf 16040419471) (lf 16040419471)) (node (lf 974871) (lf 747675606019325964) (lf 974871) (lf 974871)) (node (lf 2072701) (lf 8781713142954398154832) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170760) (lf 7822176175558769311768) (lf 87970662170760) (lf 87970662170760)) (node (lf 1126004372394033306) (lf 14161281036) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 942183) (lf 738671706507608084) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 87971199107208) (lf 13422362652) (lf 87971199107208) (lf 87971199107208)) (node (lf 15503794375) (lf 950367284521107492) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 104464343007294) (lf 16175145161) (lf 16175145161)) (lf 3424597)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 127558315638888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 97860293378096) (lf 62129856946257) (lf 62129856946257)) (lf 107213927677976)))) (node (node (node (node (lf 1138823) (lf 138546787147804) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 12886310976) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 666607512983797768) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177961) (lf 1062977062656868400) (lf 16175177961) (lf 16175177961))) (node (node (lf 1138699) (lf 900806796556959774) (lf 1138699) (lf 1138699)) (node (lf 11289920812058490978322) (lf 139653010145376) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1007643) (lf 103365233393676) (lf 1007643) (lf 1007643)) (lf 2089213)) (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 122608164126734) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1062930883705405460) (lf 7315693605) (lf 7315693605)) (lf 3260715)) (node (node (lf 10551960982613777399822) (lf 1008919572671741980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595131529) (lf 116009617752102) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 1044925280483147812) (lf 15772246187) (lf 15772246187)) (lf 3260771))) (node (node (node (lf 4630683653) (lf 878307492533633076) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 105565196386356) (lf 127554691580040) (lf 127554691580040)) (node (lf 8855446076609906966728) (lf 1062937482117349384) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13724904574675183108148) (lf 129754989428792) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1207006483456303114) (lf 13825605710) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 64324987297813) (lf 9371900858127027437632) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 6125057700878335901710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443)) (node (node (lf 954862087049461892) (lf 756691601501437980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1663171) (lf 122606687879206) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 93469226237994) (lf 7986864231) (lf 7986864231)) (lf 3375425)) (node (node (lf 123705863905425) (lf 98966650126366) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893197963) (lf 14966816816) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590573) (lf 1071946878650089508) (lf 139104127590573) (lf 139104127590573)) (lf 3441009))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884139) (lf 9372080995515052818484) (lf 130304812884139) (lf 130304812884139)) (node (lf 990909030104334484) (lf 936823494652854280) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615723) (lf 1071964476071067716) (lf 8389615723) (lf 8389615723))) (node (node (lf 113810124972175) (lf 1008889885857382424) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819341483) (lf 116007603929096) (lf 12819341483) (lf 12819341483)) (node (lf 1843297) (lf 738678309751390228) (lf 1843297) (lf 1843297)) (lf 3391763)) (node (node (lf 10330428896601853558792) (lf 1409052) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377247941) (lf 14161281140) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 127554087092280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490121)) (node (node (lf 10773348927598900822020) (lf 7600923336363444011038) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 116011630624824) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 1044926379994841126) (lf 16175194343) (lf 16175194343)) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 1080987063388209187) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583311) (lf 116561923440716) (lf 16040583311) (lf 16040583311)) (node (lf 1728663) (lf 87970862497804) (lf 1728663) (lf 1728663)) (lf 1711436586065756268)) (node (node (lf 114359947894920) (lf 927836091439497240) (lf 114359947894920) (lf 114359947894920)) (node (lf 16980091061) (lf 14160429068) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 765693304271880212) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 1946378259) (lf 15033171996) (lf 1946378259) (lf 1946378259)) (node (lf 15503777927) (lf 1062965521542905892) (lf 15503777927) (lf 15503777927)) (node (lf 8855486620552901755048) (lf 1062977066146562152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424599)) (node (node (lf 11342766215) (lf 116559507521576) (lf 11342766215) (lf 11342766215)) (node (lf 131405532717199) (lf 130856850522222) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856716849) (lf 114354578456624) (lf 62129856716849) (lf 62129856716849)) (lf 900827138058944536)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 14228488276) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573321) (lf 882780298318807048) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 882803388063350834) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812062219) (lf 11275468840) (lf 1812062219) (lf 1812062219)) (node (lf 16308920467) (lf 7527172407557188288576) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 114354578391052) (lf 1810635) (lf 1810635)) (lf 2072817)) (node (node (lf 46732801122309) (lf 9371810764144247308312) (lf 46732801122309) (lf 46732801122309)) (node (lf 1441187619047669808) (lf 950352989795991572) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 103365100175396) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 8191075032088930599054) (lf 1135023662652096540) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1044945627757707400) (lf 116011094589482) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722662989) (lf 846774597486788644) (lf 62129722662989) (lf 62129722662989)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 163834346430498) (lf 116560312827956) (lf 163834346430498) (lf 163834346430498)) (node (lf 679955) (lf 738665109437841416) (lf 679955) (lf 679955)) (node (lf 8523800679) (lf 1044949469739221048) (lf 8523800679) (lf 8523800679))) (node (node (lf 43432789794827) (lf 16912613500) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915996881045) (lf 8855446078252865290324) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804045) (lf 8781388847497343172622) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 2080579607) (lf 927828389891653660) (lf 2080579607) (lf 2080579607)) (node (lf 42336097181701) (lf 14966587440) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257863) (lf 10737877040) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 1008911880453079192) (lf 7600869293167915466782) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535388872717) (lf 116010422566962) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167084) (lf 103365099814948) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303844) (lf 116561118134336) (lf 129753983303844) (lf 129753983303844)) (node (lf 974937) (lf 103363220275208) (lf 974937) (lf 974937)) (node (lf 16980599027) (lf 1071971073140834384) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671480967) (lf 7084261376612771282968) (lf 10671480967) (lf 10671480967)) (node (lf 12819259563) (lf 122604673761288) (lf 12819259563) (lf 12819259563)) (node (lf 193520556818512) (lf 87970862792724) (lf 193520556818512) (lf 193520556818512)) (lf 3408153)) (node (node (lf 10330573028832560971784) (lf 138550008840220) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412634141899923931268) (lf 122606552743972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 104466222415934) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)) (node (node (lf 99517145063557) (lf 9371810767442782191646) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062970472298815690) (lf 129756532932664) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943823) (lf 1062952877293404198) (lf 16040943823) (lf 16040943823)) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 1144052856904466556) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635782286) (lf 139651667968076) (lf 130854635782286) (lf 130854635782286)) (node (lf 2023623) (lf 90170691190796) (lf 2023623) (lf 2023623)) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 7600869289869380583448) (lf 10134659219) (lf 10134659219)) (node (lf 139100905971885) (lf 122608297689100) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990887) (lf 801722101290909716) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 10671579283) (lf 927847081589604380) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 950352991003951142) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 129753110446188) (lf 7315742763) (lf 7315742763)) (lf 3539291)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 1062965523287736382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 7785087024) (lf 62129454063665) (lf 62129454063665)) (lf 13087637532))))) (node (node (node (node (node (lf 155655) (lf 107215269134364) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 7527172394363048755240) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412365) (lf 1062965524495695952) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312604388730732592) (lf 130854501072944) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 110511187370117) (lf 11543904284) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369155863667154984) (lf 139651802185806) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5973385289) (lf 747687700647411724) (lf 5973385289) (lf 5973385289)) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 174830805057599) (lf 1004392886386851854) (lf 174830805057599) (lf 174830805057599)) (node (lf 1089999768121016514) (lf 936830091722686484) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162407)) (node (node (lf 1279038238836817932) (lf 1144019866924613660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135164195684672269221896) (lf 116011094556710) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 7674593222366639472676) (lf 16040960235) (lf 16040960235)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 112163273670732) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 927853684967718988) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178579145) (lf 8781289765007005958152) (lf 132505178579145) (lf 132505178579145)) (node (lf 1126035163082014898) (lf 882803391284674610) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13624500363) (lf 131952939237488) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 8855355995265201438784) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826971) (lf 107764756545548) (lf 1826971) (lf 1826971)) (lf 1843393)) (node (node (lf 99516071190661) (lf 8855355973274968883224) (lf 99516071190661) (lf 99516071190661)) (node (lf 175926222979120) (lf 950367283447365652) (lf 175926222979120) (lf 175926222979120)) (node (lf 15369543845) (lf 90170691846180) (lf 15369543845) (lf 15369543845)) (lf 3195187)) (node (node (lf 88521357598865) (lf 1135039055815114780) (lf 88521357598865) (lf 88521357598865)) (node (lf 7181295691) (lf 1071972721200316458) (lf 7181295691) (lf 7181295691)) (node (lf 139104127639757) (lf 8707664933691781955620) (lf 139104127639757) (lf 139104127639757)) (lf 3195245))) (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 7600923348458071916596) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 747672308155727880) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 127551134302264) (lf 17114783987) (lf 17114783987))) (node (node (lf 1216014782356905990) (lf 1135012668878323776) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103366241058964) (lf 9372026976508780085344) (lf 103366241058964) (lf 103366241058964)) (node (lf 778319) (lf 801718806782558222) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 10671562903) (lf 864783491727163420) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 14161510560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 130852622024752) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 352291) (lf 113260301500446) (lf 352291) (lf 352291)) (node (lf 12249124497688531337228) (lf 1044951123972915250) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 91263223595046) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 22541666164743) (lf 1135014321366990912) (lf 22541666164743) (lf 22541666164743)) (node (lf 16040419495) (lf 113263120072776) (lf 16040419495) (lf 16040419495)) (node (lf 778263) (lf 1062952875280138248) (lf 778263) (lf 778263)) (node (lf 2089211) (lf 129754989494380) (lf 2089211) (lf 2089211))) (node (node (lf 114908697059465) (lf 6641584554839210524696) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004373065187482) (lf 1062965519663857672) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 843877) (lf 1062937482922655764) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 720660063086346376) (lf 1135006070465789980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6912860231) (lf 116011094540324) (lf 6912860231) (lf 6912860231)) (node (lf 132506789388489) (lf 130854501482606) (lf 132506789388489) (lf 132506789388489)) (lf 3490127)) (node (node (lf 1026915284316102788) (lf 9371900839435329765406) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 100949364644900102929465414) (lf 116011631607876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 93466273447978) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1179715)))) (node (node (node (node (lf 1138821) (lf 116561319460892) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 9298167911833444024360) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 129756532998252) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194345) (lf 1044949469739221040) (lf 16175194345) (lf 16175194345))) (node (node (lf 110512261243017) (lf 94568604368926) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378130076700524562) (lf 139652204838996) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 5973286937) (lf 1044925280483049484) (lf 5973286937) (lf 5973286937)) (lf 17114718399)) (node (node (lf 15944596496389) (lf 123155503644696) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953575583) (lf 116008006647822) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 103364026073108) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 1302559) (lf 1008918473160097820) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 1044951123167608870) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 90163711967268) (lf 16846282987) (lf 16846282987)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 12080021539) (lf 2483134469) (lf 2483134469)) (node (lf 92919873962120) (lf 1080980470345105492) (lf 92919873962120) (lf 92919873962120)) (node (lf 123709085524113) (lf 765699906710355976) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329300533) (lf 107764756545592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1206980094170578948) (lf 12886081600) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339638464533) (lf 8855365002464456196160) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 130854501072908) (lf 2056395) (lf 2056395)) (lf 3227907)) (node (node (lf 810731505810817156) (lf 9371954879332323426328) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 614467) (lf 116008409792532) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1071947981517602854) (lf 7986815079) (lf 7986815079)) (lf 3162431)) (node (node (lf 123705863954577) (lf 7527028273677414498334) (lf 123705863954577) (lf 123705863954577)) (node (lf 15772262603) (lf 14160429104) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 936838887815708708) (lf 139104396091597) (lf 139104396091597)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (node (lf 1925291) (lf 9371873829932193398836) (lf 1925291) (lf 1925291)) (node (lf 12544308436063486623764) (lf 74770549178376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056315) (lf 936856487249707076) (lf 2056315) (lf 2056315))) (node (node (lf 87420906365063) (lf 918817891967795224) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953443865) (lf 1004392885984198664) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1062952875682791438) (lf 1827023) (lf 1827023)) (lf 3162383)) (node (node (lf 711652314142883974) (lf 1008898681950502940) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 112713432342661) (lf 127558315409512) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129453998121) (lf 12617777208) (lf 62129453998121) (lf 62129453998121)) (lf 3375433)) (node (node (lf 10773348927599102173218) (lf 138549069316126) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121510062301381) (lf 122607492825138) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291535) (lf 801732000922091558) (lf 69826438291535) (lf 69826438291535)) (lf 3375485))) (node (node (node (lf 9740205152082650513412) (lf 1008922877850550356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819161231) (lf 138551887888456) (lf 12819161231) (lf 12819161231)) (node (lf 103367511432038938879508502) (lf 78068546912268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1711436586065756268) (lf 8781713156148537688168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114358941237384) (lf 810742501127651352) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953559221) (lf 14966587404) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 846766899831537684) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 87971199090824) (lf 13690830876) (lf 87971199090824) (lf 87971199090824)) (node (lf 13490512007) (lf 950373881590972452) (lf 13490512007) (lf 13490512007)) (node (lf 16175145129) (lf 936856485370658884) (lf 16175145129) (lf 16175145129)) (lf 3473749)) (node (node (lf 1324080283297005574) (lf 105564391079976) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 131405666967755) (lf 129756533588076) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 97864319909936) (lf 62129856946225) (lf 62129856946225)) (lf 878300893584719896)))) (node (node (node (node (lf 1204359) (lf 138551552344092) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 13423181896) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192777) (lf 738665108095467528) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 1071984262045827120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1006739467) (lf 1008893187614048286) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 138554572243056) (lf 12148170899) (lf 12148170899)) (node (lf 12765696389844098957338) (lf 3758489612) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 2089201)) (node (node (lf 29139004465157) (lf 7527136356769936703512) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325151) (lf 116009215361044) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 747687708834709540) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 10551960982613777367054) (lf 1135020364117164060) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 116009885630506) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1071946878650023972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 954870335466537012) (lf 4630814725) (lf 4630814725)) (node (lf 127554691563656) (lf 109963242962996) (lf 127554691563656) (lf 127554691563656)) (node (lf 8855446076609906933904) (lf 87970057977864) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13724936101521842143284) (lf 130854501072952) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9887797112474035109892) (lf 14228258900) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996995749) (lf 8855446067257749012544) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101305045) (lf 6567779558648170446862) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 954862087250813060) (lf 10603446300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1613893) (lf 116009886548010) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 103365502828586) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 123708011454609) (lf 7084360459103108497438) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634004080183119200394) (lf 127558314950704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307497500845) (lf 90167738564644) (lf 130307497500845) (lf 130307497500845)) (lf 3457393))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 109964048269376) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960574963860) (lf 1044909887320358920) (lf 120960574963860) (lf 120960574963860)) (node (lf 8523833459) (lf 107764756938820) (lf 8523833459) (lf 8523833459))) (node (node (lf 13892722831) (lf 1143997876691763224) (lf 13892722831) (lf 13892722831)) (node (lf 12685041835) (lf 122604673695752) (lf 12685041835) (lf 12685041835)) (node (lf 1585320401457315920) (lf 765699907515662356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178773)) (node (node (lf 10330573011789929414664) (lf 112161729380380) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289221) (lf 950350791846445092) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960348811304) (lf 129753110380600) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162443)) (node (node (lf 99517413531813) (lf 7822284265248361283614) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 116012436029496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 91267250192422) (lf 16175194319) (lf 16175194319)) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 1080987063388209219) (lf 92918464454791) (lf 92918464454791)) (node (lf 104465014505614) (lf 123158993305676) (lf 104465014505614) (lf 104465014505614)) (node (lf 1827015) (lf 801722100888010764) (lf 1827015) (lf 1827015)) (lf 208915598835820)) (node (node (lf 1204243) (lf 954857689203769368) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 14965735436) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 765693308298412052) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 1946378251) (lf 16107044892) (lf 1946378251) (lf 1946378251)) (node (lf 8486430125394151096454) (lf 1071972720797663268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1071984265401319528) (lf 1925227) (lf 1925227)) (lf 3359067)) (node (node (lf 15503532199) (lf 123156577386536) (lf 15503532199) (lf 15503532199)) (node (lf 131405532684431) (lf 14161510516) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695761) (lf 127550328602672) (lf 62129722695761) (lf 62129722695761)) (lf 954870333587488792)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 15033794656) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858284177) (lf 74774575415304) (lf 114912858284177) (lf 114912858284177)) (node (lf 1990771) (lf 1062947375842525234) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 864783497096069160) (lf 2885804043) (lf 2885804043)) (node (lf 133052988022930) (lf 7600959383852160712768) (lf 133052988022930) (lf 133052988022930)) (node (lf 2056413) (lf 130849266073612) (lf 2056413) (lf 2056413)) (lf 2072801)) (node (node (lf 83418980840614172431630340) (lf 9371846792941266337816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1441187619047669808) (lf 116008409235476) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 855774099891798052) (lf 15638241477) (lf 15638241477)) (lf 3244337)) (node (node (lf 8191210140627843104918) (lf 1144030862041055260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1044949476249747592) (lf 950367284923760682) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 7010564478907416199204) (lf 68727060930637) (lf 68727060930637)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 13826023502) (lf 11074183301) (lf 11074183301)) (node (lf 1342130965958639626) (lf 123157382692916) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1745107) (lf 846766899026231304) (lf 1745107) (lf 1745107)) (node (lf 1684415537856004198) (lf 1062963868517138488) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 43432789794823) (lf 17046831230) (lf 43432789794823) (lf 43432789794823)) (node (lf 846776247694688404) (lf 9371954912317672259668) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353237) (lf 846767998940528654) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 1677910023) (lf 1008893184392282140) (lf 1677910023) (lf 1677910023)) (node (lf 46734143692805) (lf 116010423418930) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257831) (lf 12617777200) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 8264952079822667284510) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 59928820162573) (lf 116011094655026) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 7674728330355460833316) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3228021))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 129754989961386) (lf 123158187999296) (lf 129754989961386) (lf 129754989961386)) (node (lf 729111) (lf 74774575775752) (lf 729111) (lf 729111)) (node (lf 16980599019) (lf 114361826705488) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 7526983234382605828120) (lf 13892706439) (lf 13892706439)) (node (lf 12013887643) (lf 116011094310920) (lf 12013887643) (lf 12013887643)) (node (lf 15101305041) (lf 103364831641620) (lf 15101305041) (lf 15101305041)) (lf 3424537)) (node (node (lf 88520954929301) (lf 12080021532) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412670170696942895236) (lf 950357388916310052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404841) (lf 107764757299268) (lf 132506789404841) (lf 132506789404841)) (lf 3359055)) (node (node (lf 125906229469349) (lf 7600959365160463040542) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062970472097464516) (lf 130856044576824) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452495) (lf 93462246850602) (lf 140203773452495) (lf 140203773452495)) (lf 3408255))) (node (node (node (lf 84122371432581) (lf 10201727000) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635749518) (lf 116562057658446) (lf 130854635749518) (lf 130854635749518)) (node (lf 1630359) (lf 10737811468) (lf 1630359) (lf 1630359)) (lf 2089087)) (node (node (lf 10403094675) (lf 7822230218754297856024) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671898681516) (lf 14966226956) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892547) (lf 8707664924895688933396) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 10671579275) (lf 954868679756480540) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 122606686961702) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255299691) (lf 747687701318516772) (lf 8255299691) (lf 8255299691)) (lf 3318163)) (node (node (lf 26940786663461) (lf 7527136365566029725736) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 1062972120357503038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 107764756545584) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107214463729692))))))
set_option maxRecDepth 524288 in
private def p26413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12540c44fb582b23ece36f87389ecf10fc7b34707887e1c1a3dbc7b90f6d3e1634a8f8488a70d442294f87887e3e1a7c2ca25142a26cc1888a1f09a627ac7c282cf1f6623c27c2c4c91f6a3e147db88f09f0b060473ac4d31cea3e140d24fb7827211d47bf810702263e1c50e4fb589a63ece78981a711453e4e2448f9288af10fc25f84569f5f051c26981a7033a05b40b480c91f5d3ec67428a169f5f04847cc4fad8e7e0c927d5c11303113c762658f1c9f5310fc22b4fa79e721cda36ec1111f161b740ac4e7d899239f279dc4c91e753e96096812500413e8e25f867c9f430eb425a4f45898a19447a24e7d9cfa064a7cfc49f09420b9a7cec10703113e6e045816c9f3301fc03a80208ee71f743b9846e9f2f191c32485069e8f3d1c192473f8e821cfa7cac7e10ecb1ee43b24f93822605627a2c6831e8a136a7c8c4d3062a39d222bc12b08ad3e3e159815689af122c20b84d69f1b110c25a4f8b8222062278ac1891e2a1f6a7c4c4d3061a39d27c3c4bf08ad3e1606981c09eab1cd439e87dd0f161bbc3c48f5503253c1621f8f049f073cf409e878d03261be63a086f89f0312e421584e49eff123479e81591efb1e1436fc7c70dbd3dee32286410a0d3c963ee8f248fa31f4c3e886729ef31cf43c5878909b53c7678e81929e373c6c3ed47bf8f861efa7bbc4d3062239d27aec4c91eb93dd62698f7386223c4a7a7cf4f0ddd198e33286630a0d3dc622186630c4d116621f84589edf134433383150d253db606a83fa9ed710fc25e84569ed310fc22b4f678696114a7b2c41b075a0f627b1c4c50e6a1e043e7832309ba17ec3394f61887e114a7afc78b0f113d762468f4909b51b7678f86dc9e2f05cc09e8f17032539fe73f81589eb705341b784829eb31bbc3ee8f578e6a0c8a7aac45f09b53d4e2ed85e10a0d3d460898f2388763c8a7a6c4c91e993d3e3ee87809e4b13247924f4d89b61e043ee8f258dde1f6c792417f82fe03240ce4f2b891210ec7954f4b9ce63d261908f478f121e2c39e4f458f023d0e3ee87da9e831e047394f3f849e141a793c3031e4d3cf624684da9e771a0c3ed87dd0e6a0c8279cc7d30fa13cde3ea876d089d3cd63b8878b0fae19c2799c38b0ed71dac3a8c7d30ea13cc63388e8d1ce51db63e3876c9e5f10ec242844f1d2a39ca796c4c90ca23c6434187d10fa61f7a795c44f02b23ca63b587d30db93c9e26486511e321f443e986f10fbe3c960c9846d0d053c8e227876d0f8e1b9c0c44e8d9d1a1f4237bc78b0ded3c8674781889e3f1f4c3724f1d86421bbc78dc7dd0e693c6632886709e2f06243778f158fba1b8a789c1471ce9171626685c483a300dc0e84707897a0d2c22a454780de1c1c3e486ba8a8b151c2a2848280c3151c0304f11848e141a370c78b0dc13c3e12182fe9e1b14742df47ad8f5a1bf20f8c53703e13c2e080812e9e13190c326423f8b0208fa783c059090508fe04f823e9e0b12dc22b4f038ae619320f8c1c3040207c21a4c32d07820d22780c3b901653bfe38786fa8e971dfc3a54efd9daa1bea77dc36f00413be61968449068d3bde04b80ae9deb17a42dd406180c207ea3cfc7c30f3d3bce0c2818300411b1e3e586c68d571aac0054ef183060b9a777c1c505213bb629285bc9dd714b4774c5f30aa13b9e0e4862305213b963e187a89dc70cb428b844906913b8601f82bd03d53b7e1ea83cd09691c963e487249dbb12bc1ee4edb8c96120a1b0c33106c13b6603084828f8314e42ba47498e921e9e3d787c08d5b1eb43d3429381f2188c0e487430d5a1c941494eb18afa071c7584ed78d8e1eb63e5871c8d6f1adc3d64ed58f921c1a758c09907823ac41204ed38086149c0f44ed18a220cb401883c1069218c42d14ecb8f4a1682385cecb0e0d1ac6358870a847b08f42be87190f3313c435b879887ef0ccc02e83f70a820dda2c4c5890b1612d2767c7070f921c6a766c71b05113b2e356879b0aa108f62be823c9d93026411d472b8e121c463e58710851f03e414746b38d661caa763c70f0d893b1619880430a4e0d72761c3310086149c1af4ec1838a07c2387c7c90e1d1c9e38483e18f961c9a023c04703f50f6e1f0849d07b53afe1d883dc8d971dfc3654ebd8d923aee3e187469d73010c29381e69d6f1ea437fc7c30dfd3ad628a803303a93ace3628743016e046c1a447938d621e4c2784eb18b421c3c3e487a48b8b12dc27245c18b8213d42e24eaf8fba1bba74bc04b1d2d3ab605384b49d57029425a4ea9899a10bc2724ea7899a3a9621f84829887082c0ff8c429d47133420c83ad07f53a162678e84871b0e342414ea19d4217f42fd8e429d4337dc2fb8df89d3f163c2f34e9d8cd619a42834e9b9cf6069474cc17f00413a5e29981f28b1f16442c784b49d2b1e0c2acc7d30ed5155e2ac84e70aad3a4e0bf80a89d231db43e386e69d1f1b94746c7d30f051d9e548859f15251ae635c87669d1704ac0b5446788da119c3414e89848609f2743c66104860bdc174441d899a1074742c36b07fd3a0e1b584cd083a0fea740c6610cf939fe37787dd0db539f634182e58dee1e2c3f142e385ca12cc1714e7b829605f40d24e798b4e16cc2834e778b5216d42834e758302067a739c4c5090a136a738c101053d322e0e181d0983b322c01780291839322e64580251881) (q (ReplayFast.packedGroup 6 0x113a837c35f0a460f72836c1a520d7036406e8020a0d3198417a867c9d971de476550678af61b52832c08902dd418e044816ca0c311fc0b5505f8ad6141a82ec52706c1416e240816ca0b31d943c3505788d60fa282ac4071efd414e7a1875f0ca21734340846907d93f6e827816a9e670ce4799844c8cdf3f6c3374f9587ce3e543404fff822a3ffc82650518ea60e1a827c4810c99413608a8631089d412e25783dea09315cc2b5835ca08f005c09750458ca21a02821c54b07393ca67948154a0831244340503f892a1a0a81ec24d05d140ee1a9839aa07306040d25037803604ba1fac58f07ea0eda81ac36b07f540ce1d883d8a0630d941f447758eea1e72817c03d06b540b61d784b4a057035c1fe502981ae03ca813c13d02e6064274ace950895409626d81730f023abc0c85023811a15cc7f65021889a407e2ac901d8f06136a80dc339089a0f0c3ae876ea03311342ac878309b11dae19c876b0899405e1f385ff0d731ae43dd4751870a1d441e1501582960082809c6510d05404618a86a8a01f3edc338500d81a603b2805c5731ef20e72804c639200f152c32647ad99161eb414650058d6a1dda801c51f06b940062f583e69fff3ca40ab4ffd8b3e17fa7fdc6ab0dad3fe6021852703d53e16757878109b13dfe1d283e69ef311f43264f5b8c9a0cdc2a583849eab0f0c24886729e2f01041ae4e979d2e02ca764c3ad07f53ad61e584b49d67124c0c44e9b8b9a0f9a31fc573074113c631f84f09d2f002c3644c439efa3cf23eec1071ed51f4e01c803d08a91f3602b84828f970d547b047c9893e3d823e3c10708b11f1601f84588f8710242cf83c307ce1d7c3ac47b9865a3aca3d7c2cb1f0908f60e3823c8f4713147bf4797898a3de23cac4cb1e2d1e462628f5485270a9c149478f89a63a6a0e8c51b03a11e2e2698f5a8693144c1a4428f8412310a0e4c1c9051d1dfe1088e968efb071c764477b83863ad20cac4cb032907be0e281ee85230724148429583920a5211dc1c7047509060e38240868b0cb41a24347865a0d1a0e7c1c3039d07560e181d487d3131c1f4444f8876113a225c43b0895114621d845089bb131426e468389921a0a0c8c4cb0321065e26581968d0b1324342468189921a021f6c4c707d90f9e26383e687d7131c1f541d38386074a0e6c1c303991d5e3c587568dd71e2c37547558f161d52005c7c300151afe3e186be8eeb1f2c3ba47458f961d1237ec7cb0df91d763dc875c88df1f1c23746af8fa61aba07dc7d301f51d6e3e9875a8dab1f7436a47338e661e8a3a6c7330e991b4e3bf86d28d831dfc360465b8f5e196a31fc7af0c7d1b663d786d88ef31f243bc43ab8f920eaa355c7c90d551cbe3e4872e8d9f1f24367465b8f9a196a31fc7c50c7d13c63ca84f08ef31e3c27847778f2e13c23bac79109e1125e3be84968eaf1dec24b46d58eee125a357c779092d11be3ba846e87571d5c1d540fb8daa03ea005c6af00153fde29981f3838a07ca26bc4c509ad064e26581929feb123426cc4c509b13d9e25e8f668d0f13243434f81899a3e02771c0351dc508fe0e3823e86b30cc41ac435f86620d7a313c4430c4d0416222810489cb13342724455887e11521dbc335076d0d6e198835a86bb0cc41ae43fb899e0fea1bbc33306ed0ff626783fc87f3133c1fc43ff899e0ffa200c4cf08011a4e26886928347134c0d1419d89a606720cfc4d3033d068626981a09ee3191c7b84e7b89a639ea7f9c14502cd3fc606d80209fdf00f41ec41a589a606927f6c36b083e0e7a7f5c59f074a0f0a7f4c3ad07b93f9e214839a88a710fc2294fe5899e0dac2414fe38ada19327f0c2b3056a36b27efc16902da048c7cc417f89a605fa7eec38f09053cde3188f369dcb133425c842509c91d1e77287469e4718c47914f3788763cda7edc7710fad1d463a8875a9fb305cc0c44fd78a4215d279bc67102363cda3b5c76b07093cf62628f3c9f23032406780209e27051c7c844db898a136a0d5c4cd03563c4a7eac4cb027a064a47cc8f9022628ba7e9c40b0f113f4636f815a9f9f041c7b4465d8cbe19742834fcb894212cc33e47538f8e1d4a7e3cf7d02a90c7618e87419f66056a376c7410dd91f6e3ee84c90fb61a0a394c7c30e513d367a6845f08ba39f27b6c4d306d6107c7b64fb186720e2a3a7c75f0e9d113621d844c8ddf1a7c3774f8582223ed4193478986ca0e22377ca1f1f0a28543778fcb06063e0c47846ef943e1bbc24289eb1f0a28547e38a1108ae2872377cf85142a27ac7e3866114220bd422b8a1d1f96132c34e8a2109b61e143e387530f121e2c3dd87810fba1f6c377828302e60c0c0c98195027211ac23680bb0d0e171c2e68a1b099e3ec47e7847d07fe100424e867d0b32181c451854f083e285a7e7c69d144219342a58fce9f63100c20b8fb09f9f133c30385990cfa126c260848314320dac50b8fcd86720e127e3cfc71f971a545124fc782e6132c1818f551f8d3f2608d81889f7f0b047df82c29e47046c79146b580161dfc35a4f8382e6132c7c14fc785920c827e2c51d0a0d3f0e09e81589f830c0c19046e58f061f4c372818a9f7f00fc0f34fbd811603d27ddc0d71d053e1634f8f848ee31e2c3b8475f8fba1d7a7dcc5390bcd057614188a682ab057422f81549ee713340d58f729f6f) (ReplayFast.packedGroup 6 0x2cc1dc81bd011203bc57982370ae610d215fc319057e453c8988bed15fa186c29080ef05bb08b416e4afd88f2193216ec03b03cd0afe18c914f22622fb457980eb057e0b7457e827117ff18745fdc22b22d12bf65ac827b13d6183c11842bf863244c45f6914f15e6133426982bf15ef05940de4af381de2b3c30d823713d5126624c8afd15ee0c6c57944998932453417a849901760c6423c84d1099a1aa4326861b0ade183c2b28b4fa29a0c645f684cd09a606fc0de80ef02ca01fc0f382c505ae09f224cc31917da2f9417a8498944f02240de4499899e128c23c84d1099a1264354864d0c3618543078bfb07ba2ffc60083bf07ca289a5a4c06f11531b04381488f8176223c0788b3d15de0c645a18b4906362d2c17a84d1099a1aa416a85e90c26186c59c8b53169e449a452c21313d5223e5a48bed09a21334269888f1156221c452817306063d3432882f511512ec625384a521812d76122802095bb150c0fd4ad7874a19448834acf95ba2b3c5ae821915ad2b3e10f8213159d2b765d88b65042a2b725f6c2f3218607f45da8bd30442087c1038bed15c245a45c4517181ca44c28b7d1410c1e453a8b6c21f15c1458e8b18b3c83f313fc0fc8020a2d714fc0fd4b8580aa014413d4b5996b22ec45ae820116fd2d668b58b5904262e128b5c20703fe2d92758c5131d6145a629f916780aa07ea8b2c57d0481458e59a820716852d3e5a782211685458626684d30379457e024806ca2bb126415d8f68a1870bcc8ae84a5094e430a143c5f3050d45368a68bb4a2bb457417990bea19f433c05750bd894e129485e515d83ae078417984a7094a090c17582bb052e2d2425384a3099a11ec26981bd037e45740b580e501522084010515d899a11ec26981bd037e01d40b5515b8ca23d32892c0990afa44928acc6b11d81455e025913ea2ab15f488e51538dfa1c741445151809607ca8a7c4a509a2133424c867d0d51453618d8bd2a297160412045538be614b42a95149800a01ba57fc1cf0a322bfa8a3c04f227d451602781f2a2871bec76a81eea28314e426784d10b0e18242f3513f8a6e07ca89ec5e9222944ee2d58506a273013c7fb513782e6061a89ac16b037944ce24284d8a263133426981bea25f027c388c711050944b601781cc97b73bfc1204b7396e62f6c5d8821716c92ede1578dbc96e72dcc5db821b16b92dce109822116e502c601883451d7a02c275bc51522563adc2d051278132449a895c02f191544a61c98ec4a24f1604892c2890e231c441205123809e448a76bc2891dae02ca891c53322430a2476781f2a23f139c27585a0a23b026412050d5861e435288dc1b51f0144661b2840b07d143560d690d4a22f06cc19551158b0e16ea889c05302c24412888c4bf1ec1443e1ca851f007a0d7a886c48b08161362050c0ff01420082885c48b09b1442622d846b09b23d3c0c95107881e17343f0868108ba11a426c905907cd1f863f087e30eca3d7c1f3845b09b138fe2b5864c9c7b00f428f839506b935ee71f8df50bf238f26bbc58d0a4a094c2df4d479af6351c2fc8d76a2031edc3c34cfda2021e1a623c4bf09820d8261dcc3b042e082c1118c38987730ec10e8205188d30ee67e8c3aa20b00e40494e21840a082c6c84d01890a3e1267ec2111afd33ae67e8d011b560acc6754d0185620abc6804cfd9c4233f415a8d9a83d7090c0f55103807e010c22a51018f6e180a87fc24305c643dc87d50c9a1921e0a87ec4b721f33d8487c8f68a1f73da47b0810121f3010409750f7893e128417450f58486096a879c4310ae20e7a878c47f029a0fec877c3b5004143b61ff83fd08fe12c40d250eb81a203b274cc19f1d313e460fa82769d333e440d1c19f034606840a68e98a1d3032c0688020a1cf020403b8020a1cb06040d04efd8a1e322c77e81f2833f05f40a5819ea1c718c479745df8bbe0d12870c14b1f11437e121825ea1bb04f43d147a18d821e8286dc40721b30e941f54f2b822a3caa86bc24305c5406e0c1829ea02b053480a4e9b88260e941b28e9aa003104c1d290012035435606981a0a1a70bc486150d182e63f5279acf35089d19963328692a19f1bfc36450cd81fa053a73fc13d1cfe3f52865c53d0a76120a864c75b078916be2d784d8a18f0ce422650c5813e08ea861c30b2183090c17450bf8486096285ec24305d542ee14387118e221c7285cc1110f4542de36f8f928b5f1f6c3c04137898216bc1eb4133826e004409950b582261e8a859d05907d942c62b68398a15f428c73950ad885a03ba382ca150d4e1c12855c4872035028e0518020a153038420050a78ca23cda382d0a7142a1c144514eed8b1a3bb2853ca1d12aa428447850a582263cf4851c7831e3e3f62850c11302e6287c790cf211e79427e14c8506a13b0cd425a509b8a96181284cc4810349425e0fa822ea12b161c28347778eee1d2c1a250938b26141a848c24f05d1423e2cf89568e0b06b44d945df8e9a1c122ecc5df0bb2141a846c52306b9422e0b98192a1130ddc24150579d5e1d7c82b8190a10f0dcc06f8ea2a10b3f64747ce8f09b5420e7af84daa103199c349507f86d60fe2807cf1f1e72403a83ec491078941ee3eb90799ebe137283bc3a50da941d63208626a0e712c41ee507186ca3dfa80cc48508220ce480c501fa03e))) (q (q (ReplayFast.packedGroup 6 0x47767a484d8a3b705cc78e51d9823240128ebc5f51aa547560f08258a3a708248ab494f8506253a8e8c31b1a7d473e14186049e4f0dac79351cd8b6209828e5d1c31ed547261b28405070d471e13e805b80b607ea8e2c5231ec1470e0838fd8a3830ce42098d6ea37f09147d2517d83ae096e12182f304b515c623e857122f93b2620d8ec8a37b10c41cf51bba1d203b2783c05d1e0d46e609e8912a36f26744c4833913213e260c18f88a36b008406580eca0df41bc1ec4085810a049c0b751b385e6288a3dec42b0b891de63bc87bca36310b41ed51af8626465e1799196a35b10b407851ab875a106c1ee51918a1e07524cdd1910f0525364cd8283129946a62cf8a20a34f0c4c8d2c2f321ad468e8c483c2a2070d4c3e9910300893d667ac8192a0e31014838513f8d6244fa8d0c35516d14146828878487e30fc4241519f827a06428cec4910785466e121825ca3330a0c1935197848643da2cac595096946562918358a31f1ac43644ead9d8a463c1ae45958cce3ab417483b78b2a0eda303c7b30c0d464e0f1825a9df70ccc77d51919e7219da8c7c52304b5463636386bca317175c30e5189866e2da28c3c4210b8920ae08a882aa30b0e94407518386062a522a3c77f0096151a8c0c3211e3a1cdc24a87d0a2ff10247bf517d811a0e7a230c3a50ebe1b542308f7ea2f715140fd44fb89e613ea8bcc08f046945de7a18686a2eb0e4c1c8823720bb010c82e517386b60d64762803d0a3e08da814c41f205145c60eb82c6a2df0dbc752516d83ae0962801c391200545a6291858b0b75458e29281e89c9316342dd44fb89f616ea721cdf91c8617cc724516189ee14042dd5159880e13628a7c24905d145362018beca26b0dcc2005131848609e2891c0df004144862d285068eeb19543ba4aaf880e2aba877c85100413a5620883391d2a136221cc3fd08020dac21c4665a22a19942dd50c3896a163c8614ead89a2199c75682e8a18717941db50b183be0b1a0aec15d13d542be14189eaa00340046a7509786063c7424a8f3aa0bf167c33b504d89c6380281ac4e31cb540062718e309fff0ccc22084829fe7048c7f94f89852e04120b3c47502cd04160a281049ea305240314f4f884640a2407c43b0d5d1ae640780208b3b201401040738d721812038c071000201ca19dc4130b3a0cec1e14f35903e0082799c31121c93cc606b841f20693cae0d084a109c93c9e06b85e507fd3bbe2e68ea18812180a735c42109c939a610591229af73a846bd4d018c623caa678c4891ffd2ede2438f32887b18c479843ab85662eda07dc43d01f50cbe19783aa989b05cc7934b8989a22e220e8c4892099070e0e181d0869300c41a441a9828e06a2600c2991ee12fe608d90ae97eb19441818f4c97db0ffc1fe837321dd2f9626b84170f0e1edc30341a983523e221fac40b06ca0f9a052c4b5014a0fd23e1c3a50f852f4e79184951e6d2f060c084d30cc2130425a4bbb830206725dac1a7028e05b40bf8f98975b0e9488c4b8988820ccc3218482905b100421a4827904e20b25b9c0890ae920ae3188f34904f209c2cf882a96d312dc7b04b53866a0ccc21080d707f50f5e1988335097210ac1eb4b4388522d0a5a7c16109052cf67348e0f0bde39aa436cceb1a160a8c678428f98762cf41478d89042a3132435c46d032504de216813690d321a4203841110d521a6436840b10d104de1988335026d2d2e20383a5219244ca5a1c3310666022c1cd4b3d9876315c6ca82031b952ce6198833321611b9637291328ed734040c9476986ca123c19c8113089a1dac3b4875f200119be337844e966b0bcc12181e304b12c562b1905e960f12247a844a7894e2fb4581832b0366228a253cb0306562bfc15f8bed094e1294382915d05cd2bfe5da82bf160e0a84142871f0dfe2da48968afe962313747a781949617124c7a64b0796b22b3c5fd8b7296070afc5f68a1495fb01dc84b4afb8baa174c2834aef85760b9a570c5970a0d289e02791208eff07143bf43e18b0e09ea15fc2bf167a0f845818aef1696289c1379162944f09a413a826f16722d4c59a85810a6e4474452d1590e250f8657d82bf06322c545858afd07c22c445f684cd09a606f45708a27114a2c1a58ac31917da133423d84d3037a06fc072816b05ea0af456789eb111e08da57dcb3d057e0c6458a917115f62f9425384a516860aec5c44b43a2e22fb456789eb04de08ba59ed14d17da2cf45d68301063211e426884cd09a60bd40df86a90c9a15bc30d85650c1e2b844f58b4f01ca2b3a59ecb4306362cf25d6c31922c12e2613482ea96ff188c14a4af7842e27aa579c6bf0e252b865f6847b057a0b740b542bf857e2bf2513c4cd09a6289c0df488f89a2133424cc56f0d510afe18c888f09320afc05d83e115c22fb416e82d305890b7629082dc95c313342698af687c31344266913101de186c17a86a8857f223c24c80bb06322fb415082bf15e614945708afd22de0b745fa8afb17760aec5d68fbf0c4607f41148b7f07c2451a570cafd17a602ec24c82bf0a4a0c645f682a122de2fd45fc82dd15c245b40248afb05763efc5e082290c462e2489f83e18e120f847774afb899a11ec269913495e7223c5e980bb15f6025c18c913117da0a8426784cd09a62da45da802f042627ac89687030d96) (ReplayFast.packedGroup 6 0x62478f87831ce613748868a8b080e29b48198a78a557041c4bb92a582e63fee0c486e31e3e3abc3c192a5211503360668695152d03363218977139a05cc42880cd090a3c8c7398a410f021e0c3c2875f1e3e3ce43a981891ff60c0484085c70bc2176c2f28a830c9a152c945856914da0d941fa840b229b12441c284490ce13fee426897714c205cc73987831e3e062408c818b0f023abc0ca8097109e043484581430d561cb400586d10d9204e43c6873f06463d2c3c28753090a3c8c06188bb02a20b440b5821f011602cc5368339239103365308643139a22ec545914d15163fec757878109b61374245840314da40cc0458a7920c205ac0778407073605240a28a8306a603348774ffb92ee05cc3c8832102a2213c426908b032a04e422f81410286136c0b5878301123c7c4fc818903160b2401680971ff6047a8a6c3012102171c2f28a831ed23dac22c8a79080e137420383a5066e1e043c1875f0eb641c451083c314da090c8d7859904ba3c0c769507d811205aa5a5c0d311752c2e7398781244e171c3c1875b10a22d2c585914d15052c2e1e2907d16153b6e02980571db54aa60698f32a54f402c4fc52a588be136a1a7c34f01060e6a951c1810cce0c54174525d8a6e160492e470b8e1607ca669ccd319a20e046134c1d80563072950c51d0b754a7e18b80e10d2612bc259840108fe069224cc4990c994a763bc8e710c4a12d294dc145024205a2794c2cf022601ac7944fc79f8e136a94cceb91ec14a5e11b823503ba07d481e4f499e923cf294ac2a31c554a4e2be8bdb0ef5430e268868b21853f8618181730ca23cec70dc46d1e39361610c820d1b09340e7f08d029b3b386c15382b11b39386e6d682ab1c353f867f08e38a5233bcc8a7528f834e3c4a946c4c10b7241a27b6cf6d09523f92945c5071d3a4a2614c9074a50f1d7c7a18f7f250b11a43405283882a1372790c1111e4149fe0c0927e8f2f1e5c191508388ba420a940d02d0a0d49fe1888e86a40b1064902527d84be0af412e527b8592466293cc3eb0f0149de39a87970f223d0c81fc45d207d4776165848d23b9426684c86928d6b1ad438b4f578606489c7ab51d188ea05aa828c48b06ca414283bc40709b241dc3c04777865a1dda6aecd5d23a2353a570c441088612a42558ae0a4eb337c6b482b31a9d49ce28f835e9df30e441ac474988923be43a48634a4e314fc936526f8b620f6a936c06103f6017c241526b86164692695c25305b9347668e8d3f03fe34aa934c0f9023d499e28c82b50066074a454c02b115201ba932c09f047e030c931c6d30e2d498628781d2a4bf08040e9525d83e60014120525b81c243b23cac3030f2949662cf86511d361f443b04f299e52431a735c4211cd5440e0a481a7019e0672819c08b097a0d2c383842922060e6c09190331df549061859240915322a40e14b1182e62c42864c3a5080e167c86484dca49306bc7544d23a492348a8a8ced50e4a4544276829483cb458c12f81e4a4af00ec0f4c52103d14956222843f0269494e024802500dd49467d28f048b2b0c540c0866709a21652927c45f08d60e22577c231057a2bba711c2071d8136f67118dbd054638e23edc651060605cc7ac832308da1f6a1f5c75f1e860faa172c3030ca21a141728fd49a030b2c680524d820e3c12925c097016536c66c78db10416360a691cd191a3608846914ced99da0ab46db5249a492085c1098d54a493350c10d8d3ca48f1514844524582221e52921c2f721bd4906178832aa47f41e43dd5077898e41da91ec0ff025d410606980ee87d70fb41f58469208139ae06a8e6b035e127425083fb08fe06723dcc51307821ee27d7cfaf02fa2ed291dc45d1e5948e618182cb06413e160898794832f0c0c0cb476581be44d20cbcf431d5e065a37ac6f51f0a1d9422d83eca46f01648664e6b835e39aa227c485089d112e242844a8ae310c42b85169879a45a2863c487218d1ee601887b8a1e3052c878476988121da291ac3030b9a489a919c2c91be148c61818a8ea45f17949144f2586063c920cbc195032e1254233522d8bc61002915c5c724530c4c84047db8fb61cd2913ceaf1e861a14343849510d548962cc92238a9e2f92910c78109b9487e0fb8234a43b3df40ab521b8b32437a90cc6690cd62c5474e86450c99485e32886729f1f3e3c0ad4779888a110c14f46338ef218ca90ac24d015144d61d69134a4272c5411b52118ada0e82907c06501dd483609e81969e4f107c793520b8a4a075c2df45cf817a173c8024567a2d609fa2aec5670ab9482639182888abb15742835207876202a284ec441213945de8bb8780918b230420b88c480fb01f40b55205875a0ff2901c5b90cf93a3674686729ea307d47a84fa1899e3e8289bc35708a9448e1b8854881b7036c8914f8d8a0e3a747c65051881641448864e8f9d1e44da900c37109052abe20a8aaea07b3bcc81e8020a3ff17344be51fd856606228fdc1131fb147e617e9170a3ef43ec7b843618a460d828facf3b23bf477c19051f3807e04d28f8c2f721ad47be3c88322a3db09b430e51eb85123b3e76781eea3d30d9488587810ebe41527c4c1211f11479e181897aa3cb090c13b51038252440a8f1c2f7217d3e767ce8f68a3c303b407a80bb08060fa28efc7371e3e3eda880d1010c09)) (q (ReplayFast.packedGroup 6 0x25c04e8186819b10ec4bb84c5009a2444427884d00161b44066846f200a18841c4446f898a15fc1c4c6d502e60302066c48d098a14d4060813d08dd006e45d804d122225dc427884d152e006c54581130912033454884db0f021e0c3c2875f1e3e156479c86df1f6e3f640c4818d089a19cc249817502ee00c419b8599078229e41ed841b08522a0c5369119070e002c36880c0870f012409f8156819b0e1c00d8a8b019a1a6454c804d122225dc08988bb0f2a0e22066c4e111761a9c53080cd035e173a066c977152e22ec3538a61009a244400d8a8b09122f4c52081131d5213947c08a6d0806108453c8f291506431c19c83a513f21dbc3b690ab0eba1f548d481d70199006e00d88bb092e06dc0d78a610b9f27342e78977009a24445a58794892f006c54b86a70d32298454c88bb1f0229e42e2842115060e9432884c912ee0134488867108c64aa44e681730606125c37c8fd48ce3194445d804d122225dc1c28389a55227321c2c13d02e60c0c73e41a181a63a643e980ec80372a5c54881a100350c360d6832a834312f453c84a103420c3454c8385139a2884321864d062e127c45d88510d2614e460084a105e643dc12582490a0e3cb428f8458870b0134488838912ed0c36026891112ee123426d87831e7212841868a61070a27341c4cf830602465c5104385a1aa22ea186c977242e06ac8d489cd0622465a0d0c04d122225dc24684db0f063c7c45d8a4102223f644e6831101a606940d08139035a0e2485c40cd9eaa166412d91a88037013448889771522123426d87831e3e006c4e681731f063e2c1808a4114420bcc7b491a500d30aec85f401b809a2a4454b8069087e22ec42884d303020c4400d84b50cce03347b48f6101a6010473d812e819b3da40968e99035a1aa200dc311030222ec42884af00363da47968015014e033415c82ec803712bc0c0804d122225dc24684db0f063ce478f8a7911762904088818d1f6e19cc51083bf21f63da47b08041025e006c07e8671076e03540d28301061a0e12338c04d12220bac17682f106020e168ee8a6080d301344888a91091a25dc54b884f109a1f741d183ad15063e6c52081111f661e043c187850ebe3c7c79c87531f1606347db817502ee19c4339862f0c563d9c7b08a6d066e102c1b283f520a20e142bc8069004a14b48024fb3809a3cf44884f9b8fba0ec4258804d12222a4424684db0f063c7c7cd89cd1ed6470c4bb4f9b917621447b58f2d1eeb0c348084f2d825a3e9480a80cf03493c960c084b497eb075c85f47dd809a24444bb8a91091a136c3c18f1f17ea1f747db4bf58fba25dc54b804d12222a4424684db0f063ce47b38a6d0ce6166478f87810ebe10fc45d885103123f640b88493139a0f7c1ee84d306ae106c25a8a830cce446435480bb061a06b40d14bbb864e3ecc0aa4b4b809a24444bb810702263c145454b0b85f20caa0c3c113030d19663218f028b9f1a6454c454d82ea06221c4c2cb14c10e1e3538a60819b12742578f6905d2029c7d240ad9f4a3da2026c0cd255a0c64056804d0d5106ae0b98bf4809b01340da88ba809b01341c38a8a809b033454c80ad152e19449568977009a290479b863108ba313479689cd060206aa1c3d2ad019a2a640568a9712ee0e1c7f08f7513990e1e25b804d14824ab416489f911762da4782911b1d520224020835d20b638fa056c8bb12ee4ab40268a41019a2a6434f8a91015a069c4e6830302e62fe45458f87020e3fea056c977255a1a7c54880cd1532013452092a9139a0c0c93b8bf906422a2c1648f8713f2041c0448fd902da1b8c09c8eaf2115013602688ba812b1a7c548404d92ee02544e68173009a2a4405680cd1532132488d81b5084229e454183a50d3e2a5c3288a2105e62d1436a90df0f9e166490b4095809a3dcc548404d819a2a640568403255a13743c0804d0176065c5a589cc809b25dc95680cd153222ec58589cd060605cc0268bf5152d013622b8a8b1176033454c92ad12ee02b420184dd0f0615643c08eaf109e21347c48b0b139a05cc88481971e4a064c913804d0cb2195c09c8141012a03ac1c3810702d50e1e2428f2f1d1e113401880970a2e173c00586d1018502560668a9912ee05cc95680ad080613743c08f250cae196424287850ea6213c428884d02da3e6c0b4806501123e64536810713f202541c383891e5e145c19f854d20092c2e0a381a7177519e626a86a88683051c1889038815b22ec42880ad1f5e2732056c977255a4ac454880cd153205cc5fa8a97015a4a3451040ad94f225dc0b992ad25622a440668a9917ea2a5c22b8a8b1ce61e0c51083030f023abc8458143028204e491385c7032e02ec3ad8f891e9a195c32c8491109e2144426867920d2166458580ad25662fb454184070b9e0d041e14b0ba55a033454c830312ee05cc5fa8a9708ae2a2c73987811d5e422c09c819701763e2458592b380fe049c0b5467985ea19e486f52b190a222ec0da929b01e203d403f90e8a55f05cc181818b0dc63abc7a1908b08da404a956ca61255a1a9c54852ad94c222ec0d992ad019a2a640d489cd14420bc419586a10602456c54b52ad92ee05cc0d489cca557432c2ba40cd819a4a3c45d40cd819a1a6454840cd8d36190c4bb89cd02e6033408392ab060242042f28a831176) (ReplayFast.packedGroup 6 0x1d7c82a836708b6436405e8f391e3e180c8f484c7050615543ce86c70e8a02bc1a38173101e3c8c7db86770ca61d223fdc04d107e1fe43fd840709ba1e0441c923510b91ffe045816a8ff7217441f8ad719d91f86009801f003a006479a86a50d2e20e442e81370fd221f441d830310fa21a488587811e861f8423690130d3a215a3f0d10b0f023abc009801f003a0064845859c8eef122c838875f1b791ae61d287e1250e1a043c0845d09b111be2378f32826f04dc3f4467986ce1dda281ceb307e913fe2a78788826f004c00f801d0032167433c86b9107e13fc42e8857026e0cc4026885719da1734888883912ba211227fc6790d7220fc28184ff0ff6179c42e81ab009a20e4207830b09ba1e0482980bb0ffb09f412188248ff721740d586a5107119e633c87f88fef0bcc5fa47f586621fbe25e8f608fdb12f422a46b98cf2190c26889cd107e1a5434b86b909ba1e0c3c0875f0c8648a42e383130cce1fb23f5c2430626199c26883350a0a110400f87eb09691fb61dc8505003e215c5a183f5104a12441218a8b09421fae8cb8e7c8d73103c0264679a5520cd42208bc1030213540d381ad0cf2199c18a8d93097a39d409c87f510ae004c00f801d00321fb43f586b91a021ff48d787fe8fdb1fec3fb848517a61fb48d787ee8ff71fec3d18825059646bc41947fb8226044441491af106d1fd640387f310ce21942468bd3106a465c50a46798fea0cd42208bc1035a19e23fac6970662069c19a8441178220fc8d8859910121fd43c18f1f1e72215c90b86730ff620447db47f59e7a1fd2404c8171012206426e86511d1939fe2dc92429cfb0a7c1764a8b86620cd479c8a8b0ce537d625f83311ec13756216926e8f7b06bc3de4dd3a47e1812676c6a110ad33ae2428e9490230cc4083811308b221ca404c40b081e202443e881090db21b467582a7055633b26dec78122b136766ce8dbc987b0abc6a54b4390762d0c41e4b89835e3e023abc0b31d8e4592232c4650ead2ce60d38c3c8ff3004c00f801d00323cd23fad10d09ba1fd4201840f16721fe243dc147171121c61988871222221ea43ec431167121e61988873222221f2437c33110f244444374dcd859e46626e4c33116d1371e3308d92905712244154d9389a6060484e486d99d621b415282a91b6d320e1169256989f121c79144a5895612942414c4b89163f4a2d6c5ad22411f0e1b283390f851d3e1b28339074a47243a783e8989304ac0b44c4389b611748094799838a14dc3cc4c3d828e418a09fc40f0b9a04fa5dbc1af25512d2e34f8a22960f0c0c5124a99840237da54bc449031118ce28b863295230b2c8ed4a8b8b320f7a541c12b08b1257624b8f4092b30104801495782563daa455c147034e3dda3eaca170faa228c2178fbc910f10242cf8651242e173494387ce833b051c069819c8fab285c47887d51d52228a3eac0cd0976288c44385e91dca12ec2e084b709be255c50c859f1ae6320c45b83bd091202543b686990faa485c45549579dca286426f85e91dca12ec2e0849d0b3e35cc2048fbb1435221e2f48ee50976170424e895d12ae167c26f88871ae610247dd8958819b1a8c0664a79859604547e14911922240bc0b74a6d9db2491a530c173160d29066eb8d8305563732510ca211bea374c0ff8dae944328846c982071b0d288610082131b9127e66278c4903fe30f24e6c019003e053c7ff49779baa085c6e349239b0a312a488c04106b522ee0358113176d21460b9813d0db918260b98e7e8b7b147430485bc8c6f19b431b484f838e027c02486aa909b03e48a8470b8a66013c38547dd88920a4c1a4476f8c820a7a37cc67b0b811a461e0844912451a0e3cf87128ce30b2c85c45cf82e647ba2bfc6cb0165153675c8458892f0c0c913446f838206fc0a39038827f49e4899413b82e63d64191846d0e6a1cdc7a18f1f1f6e1a0a04ac1130899013604a8107003625dc026891102263e1c54540cd8d3e006a04ac01b012a0134488897709aa04fc530813b15320e244e68181019a290416590b91eba0e3609c83011ce90e261818f82819b006c0668a8b027e444419b8f87025a12fc834859914c20afc02689111e7a1e1436f87830eb6198421f848d1176214425a8edf074629e484683c3080e2a0c81183b513f23e94167807902b23fb409c864b0719033602689111886013448880cd0f0a3cf2066c04d1222123445d876d089a0cdc0668a830712055c032846f14da0dac20f839a88df0134488848d089a0cdc00d846f11750e260268911091a113419b801b11760e24536846fa18e29e4227c4c11ec90e2645d804d122204f44e680d508da04e420f8e850302171c0d28301067e2a643488f6c867f45dc79e40cd819a298409fc6a10035033619f8a6d12ee0134488848d0eda113419b80cd1f26055c1678065254d0336026891112ee3cf43c18f1f091a1db422680cd00620632066c04d12221db4227848d089a0cdc53683890a2e006c45d80cd14f210a41ed85b9144104ee34a801a819b101c3c18f1f0f021d7c026891112ee11ac09d813f20aa0fa404e80cc8713006c45d83a3074a29e4260842907b10cfe4bb804d1222102c7fa87831e3e3acc026891112ee102c7fa87831e3e1e043af8365091a1db4226833f089e145c1fa9119070e02742a680cc813b)))) (q (q (ReplayFast.packedGroup 6 0xbe412f82dc8ba71c3c8b242f9845a0b7419b84a9087e126c15e82b704ae0be41ef8bfb0ba62ef45e48b2117022eac1e08449040e28222e9cbfb09360cdc25483df045a174c2248b23163e2cac1e08b1b040e27c22e9c49b066e12a41ef822d0002026421f85d314122a8c1498b1f16560a0c75845d3845a10fc1de83c11772301c5ee83970ba62e4410389f48ba708b42908443088214fc28385750ba62b82149cee30e860a4c387916517b9000621f800116b62e742ef81d305ba320c8878257057a0adc5cf8af1174a2ea45cd8b1d0fba2e622efcb9b03a62b4c0008b5b173a18d458e815308ea05ac5cb821f0952110c220843f0936148457885df045214fc4768507175211245cf905d1d863ae41c885ab07b918d621f8445007e0af409a45df96fa012c0128b97043e054c03686bb0bbe1de45cc82a51099177e5cb821f173a00045ad82a1056e21345cc45bd82a623c2276c20713dd139e21f844523e50a561bc8ec2845700f41b042198a3a185c2ba411f8a72047a0f9c449078228a2000cb9b00022e7208fc4430882147484a40378bfa0a22004c15300e1001e024806e80032e5c1098037052a00045be843f15e200bc0e686fb0e061c9436586c103a607cc569821906f2001c5cf851f24e60d6402083b9163a02cc0a9800500d9001e0178295039a1c0c36086cb0e021e9c36c86fb0e4a00dc28d800902a601b4002800701660ce408f4009963a0ae45d48b990c4618d419c80b300122dfa10cc07100de054c0038b1d05722ea45bf8b9883e714fc57881cb0886110421f822b221e27ac5cf825d0a3a16b42ba8379072e177c1de8ba0806f00dc569800116fa2fec0e94037806e2c7414a800116fa110c220843f08ea019410c815302d6239c47f8ba924ce11243818b9f0d82074c29f851f0a0e07cc03888ef06f216ac8b941f38396097447741d388e6193201bc295087e04cc0a88475088a04d401c816d15a608640208b9f0a362bc401781d30e061b043658865161210fc0368071000a0dfc0598ba1067200da0f8c43f088a00e461e403781d222da019c4a9087e126c837835a8003000428c8ba88003000438486fd052a497c011802900662b4c58e8c77166d000614a8201087e07c439286fb00023fdc0f98ba309ce497c01b8029173e443c5694001840210fc000804b24be4984569851b1746443c5cf429585420a8c3bc8b9883e308047608b9d040213b40f88b99052a001c0f741f18a662e8c0f88ba70402110c222829f05720bd41798b1d175216f49338ba50e061d2c0f7843f00962b4c8878b9f15e20f047714c77887e111461ec165026130b6592815315bd3076568815316352b5658f815315a92f067628f6096a70ac494a466f891219ba5a1c3bf18052a661d582d310d92a2e25483f893f30c9478d86848757340c1d58cef0562343a4bbc58122ae1cac120487d820204c2438ce8d09b121a668f8d190636346a433c30324ed177e01b85de90cb00948af4369890a0da242fc07b1ea102562448094907f094c77645bd8b0e16f241ec06518390ede5a98136814f029c1db47cb897a1f2a230c4c708c120ee8ba9172906f12347e14835811a43ca419c2bd007e04ba414c40f1ba5177e28d85df0385209e104820713f1208e25e91368e93145c3a4420f904e208c6d88207041e3652413c82712ee084c10d8dca904f360c6bf82211b11208e0ff8205153120667148d13054a390240bcc5f185a0a9462d481198f231ec1538c76901f351c40785ef0be635d2407cd450bd6350a404c04f1d9e0a12403c6b103dd1ff6027914303990aa61548c3c8ff708842a847f986f20dda00dc695151a1a64544869b14ba22dc94789c9003625ca3f9c5e5253d1a2618b85e501c24a7c34490988cef1a5c02644698b6210b46ea861d221e03ba05ec1af08563caa00dca1d03562a3c0b9884110862114336831308d2420434b85c70bca17842ed801b14fe103c05e84dd116e1e043c1878d1d5e3c7c39f81890316041c0168677147a3e2c93d810b121a27d4044816b027206443f5c0970fc302fc74b4677a34e2cd484f44698356190c54743d7939226d42428f3686d3044c80f433f897e371a09bc3690ff204dc19f8838826f1a9c09b433f826e20fc009801f003a006435190ef067e217434f88570606173432886850fbe3ce490b88870b321fa41eb883c832b05cc0ca43c5868e0c9a1b4c3690fd104de09b884a86d34aa409b81af10950d1e85b8738867f04dc34c884a826f04dc3f0833f068e1a5c42e4347907a060441f8407074a063c26a885d0c861a547b786670fd6171c6c9882723d248fc26184dd088e1e043c1875f0eb63ce486c905507860f141b48097006203043688ebb068e143428b85ff0cee21c219fc1370fd21f8441e883f0ff622ac18880d30fe21fcc234833e8ff70c0420383311156034c3f888051fea1e0c78f87f30d7212543288fab10ae444442247f38b8e1ff2234c40708ba11a426c90591efd1f8609b883d0fd21f8402687fb0c8620fc20387f906620ccc34d86952452171c42b859f0fe647a491f80bd10be17fc04590428fe7167c2038331066613748f4923f0f021e1430185ff0ebe1b7c2a5905508d6116c05e87f310be0e74032808d02b6088441140bd8b3e101c91f85ff074a13743c1875b0786143486480310f02) (q (ReplayFast.packedGroup 6 0x28aa004c0990526084c37d87030e1e1b2c36085bf22ca026421f8b2b180e02cc2ab8413221e002457345bf813210fc23a91551656301c30780b3015e155c47c910f02d514a62948c0916e22f64602857d077e17ec1098eb68a5308e412e8099088611042e982210b7e27ac29482310a860b4c28385770c462f6c8c84623844202645ba8b6f16d617ec27445df805e00b458c45d38a1635ec5ee8b630afa085c75b45bf847212b42548441088a08844f58231046e015401e802104e602a2284c04709d711cc10c44e986361c4427584e9051a1c7c3cf8550839b2c940238099047212a424d802d039a097c1ee8be917de15f41df85fb016628ac366860f0d6e2fac28485a08aaf0ef45a1450b97ba0efc5eb41cd97d20724023811f047210fc0e68beb0bfa142c12c8b6715ee182c47c88a701124742285c11f17d6161c22184410a4a1a0c2838bd10a1614ac11085510a6f1ccc90441cd823e161c01680990542110c22080af0d921bfc3cf8beb0bfa46445b385250d06141c5e8850b0a561fea0e4c04703922c845df802d013208e40e68b5f0b7e1c0c36580af005a08e404c81cd16be16fc38186cb087e11c429b8557178a02cc1dc83bf17920d848ca803d023e0e7a2dfc2a105262ef22abc537047202640e682a10c26155c2e985870a46445417e85be8ba72d7c9498bc88aff174c37d455796be00b404c83b907a22f243bd857f0e0514de11c8099039a2d7c01682a11786146c0ea86fb0e061d2c3608bcd065a2cfc016843f08923b8c1de88b7178a03ac0748ad9161a0854427810910c907362398bbd179a07345e1820d841a19320e6c02d087e417476183b906f202cc364879f0d7e073456c821f001107361bc843f221e0e4c5e38bc5044217f42ab40478392026431181cd008e0adc5e58b810a6e2ef2023c1cd0c46026411c843f170e2fcc5fb8bd1040e18dc4bb8beb15be011c8878be68b032f842248bd4839b188c04c82a1039a2ddc5b18b570a6f452c29b8580839b00bc34886fb0526177c0e6469181321c3c11d4623839202641508623164a2c845968b23056e452c3598b188c47072434880990542188c3418c1117c22de48a586b39dfe0a4a341c2b717ed188e0e486910472110c220843f0d06188c15b8beb0a7e08a4290804715c2141c5f3905d0b563ae2311c1c90d0600b4348809905420b1c359914b0e261bfc36c862316c51b6616982a105262cc45b5831b05e61ad61948a148d670264221844117be2ddc60582930a7e1bec38782410aee15f4283851d18191a0e23990068c6f142c5f98bd122961a0c31b4691813208e41508bcb177e452c38986ff0f3e2ef41498b5f179a1a445e386358a5a142c31a4691979a14fc1148521008e2b845e182571d7118de296863584423ba2311c51903a9177e0ff8b828b031cac7114219823e19320e4c099054208642c081c88433026410c85818d660be638a823a852700bc10981cc850f0884143421985423b9c597420d8a420be4023820d03ae08647708bb284332ebc21f847502d62c7c56a84491219083602382f90a42086414981e713d6003401f858108922b24591820d22d62c6a2c0c43f14390a4e12b8bb284330be4023849b066e12a41ef843f08ea08640b58b1f175e2ee456a869084330be4023927d0a4211d40f3803f02d6071c58f81f389360cdc25483df087e112447b8a2902a60f045ee41c789360cdc25483df087e2b9c0f98ac8808f0be419b8521095210fc24d804707be071c10c8ae707820a4c0f38a29007e1124564429395ce0f04000809904be49f415b8ac905262b6210cc001087e11d42c0825f24fa0adc0b585df043e0864595844902a623b210cc031013208622efc09917ba2c8c5de83c10525160624d833709520f7c21f81e713d600fc10f8b2303e62f720e3c047000200c404c81c717ba08661e08756838f148417c804703ae071c21f84750432041c224815302d623da10cc0010a4208a40eb81c703fa145c19684430882086429c85070aee160458d8ee1170d1606025911d100e1c4a0e3c49b066e12a41ef843f15ce0f04514844915923b8456f404780020be428b832d013210fc23a811f008e07f411481d7038e0864083844902d623dc0a98c1d15d214dc452914a843308a40fe80010132086415e8b2d159225dc58d4219845207f4000809917e616048a5871904322b2456882bb0f32188c56c4219813225dc5c341c795b62f7c4bb8b82808f047c00082f9038e177c5e882f9023e00040e385df0c6e2b7c4f5803101322fcc31a914b12ee0ef43898b8717d21afc29f804704320de40374637843e2b7a2efc2bd04ae2c8c564821f13d5071e018832d013210fc23a8107089205ac2ef82b704ae23dc4f581c7043e0b3c3828aca838f071c56d8bbd17be019c07c86b52295177e083847502d610fc5e88adf185a087c47642f98a2e000404c82a1045a0be42ef811f0db2112438083b9077a2fcc5f4914b072e185c10c871309f61efc31b470181323b8c3a1870f22962fca36cc5df05f2145c19686d9077a08b40008099038e1c042c0914b0e262c945f482bb072e2efc10c86230a561e4a380c11f17e51b662ef82dd05f208b40188001013218d608f8517065a14840e3844308822c945f982bb0b022efc12086230e263aec3c983450a560de42d685748bbf) (ReplayFast.packedGroup 6 0x3dea2dfcb691e2e3c122dec11b1f923a4486345818a2600c41a245478a1e087464542118422151a2bfcab906722af22a3c0250a8d157e14d86268abb12f47d04557897a3fa22a4c52504ae3b82295c421205514a600690468a1716c41ee45098b3618b433a44ef8236044448d44eba38a16ea274c00f206d110608a897e87cb147c7b043938a820dda1a4c2cb11d10b7609c90b8858b127c78f8f9c846300fc0f441e783b60962023c1e7046227ac5a5866d0632228c02381b522361a8c5b485c5025604a43ea804d20060bfc2a78d62856f0c0c14ac86b202508c64f58f05008f2d2c3368a1d114606d488d86a30faa28642e0804d0a9e167c20983391aea35cc0238d7083cf079c4518219836a41920f3c10703ce25520f9c3b52429079e0f386990d462d2c4d981f3169605cc0c486e30dda1f64512804d160e489c106c5ef242d07ce51287db1365079e59c88a283970c44836419b86423cec841873c81f3066c07481be8013002407c82c6838f0f045f340478a3e3be2004c0f90012011c00040f983a6071c07c800900020a8425484750936079c14983df03e6094416b82dd02d608641188b2d164e072c2f78579041a0b12118c23115c616f45ea4231887e0f0451488f3089216040a98aea843311d40b58293087e2cac5738c031792303c5ee802d0892054c93488ed0dae08a44268b9083e7126c0f384a905260f7c0e3843f03e608b45f78b2517ce0f04504844917ed07ce0f38293038e03e40f941d58a260752106c6b7241107ce5f78adf164a2fcc5f380250a260f040ea87a90f563aec35f86cb069202cc05c8005022601b20f3c521038e002400084a90886110424d858d0462094c69581e70abe157430b8eb907b2170c17a8adf17ce2fa41bf83bd140d079e00480011aee0ee441f82310a7e34ac0e380f9087e19ec5c38adf164a2fcc5fb802523a6012c384870d0e8a1b04771820c838f071c0ff820716c6071c1058209040e00240008adb17a2094416e8bd8838f079c0e384a9087e126c0f9821920ba3b0c14983dd171e0e4c1118ad08433071c0f98b91163603e45c98b8d0a260f040ea87a91d763b8c5ca41f383ce071c07c8009000211c423982310a92185441f82f5170d079e0e38b5704262e0a0eac5ef0af20f042d041c781f2002400081d5038e079c0f98219042608545fd8ada843314fc10c8265087e2ddc58282950f562dd42f78579056e2db48878acd043e2d8a15bc2b7058b144c2d042198886110410c4295812e00b4365829516da02cc15bc3b9077a0f045b78b750c2e163412a8f0c852b1b4c3658097087e443c28f8acd0092030c1f280b316de0ee477c41f3838e07cc109821717b107ce5b8822116c5079e0e381e70a7e2d9c10b8bea83cf071c0fe81fb00aa2d9c10a8ade838f07f40f39167001200040f3823103fa07cc56f8aeb04a23ae40e38ae283e7002400081e7046207540fe8475043e2f441288eb917c205ac0f98bd4852712a421f849b20ba3b0c1c883dc8463110c220858d0a4a141a0f3c53f03ce087c1118bd883cf14fc0f38ae504422b6a0f3c4f303fa00240008441088a00ec02a8b5d03cd07561508009000207541188ac9043e2c8a118c441088a00ec02a824d004107562218441087e177c58c8217042a2ca456482650a7e443c5808b27012e146c0ea87030d9602cc0e582198b1a3f1207cc009000209b407c41c9841644e207cc0f90bbe072415082310431071602781c51daa1aac277914484632d8c58781ff0ff908660e480090002099c5c1420d80de0a545f341cd8416463c89c40f9801200042c981cd03920a845918bd917a20b5c1368267177a2f845878b8301f2082c89c872716fd073622184410a72148428341c98392002400081cd04a2099c135820d17160c6c50a83291665083600480010b2607240e68251088611cc220820713d6077c28385390c990736004800104ce072400480010b26110c22081cd0a0e077c0f18521041a27aa0e6cb870a72083429581c9001200042c9821904da27ac592802d1626073404b91450c161c2490586c71e0108660048243000107365898beb039a2fba106c20704422e3a0e6c5f91cd1072e59583c1164d07260048001058e011e16b82c4801307240e68009008e08e423981cb041a086412f420d964a11cc326843f08ea184416e895b02d623e20e5c2c7039307340e581c9008e0a8415b820c841f08c410789ea84e30bcc50a420d841a0c6c04c828b0e3e1c6c37f870f052645945ba811f16e20884274420d85a62dac149821322a5073602384eb054207240e581cd056e08e412e82d3041a0c6c35a827105262cc2138c0990df61c3c8b28b50841b02645b58bfd0afe0a4a0e6c2c7001208e42398bf7039a08345f341cd887e417476183d107222fbc2fc8bea839707240e58bd1056e2d8a0e5cbd1039607342f4802f01320a845f0851903aa1bec381870f0d9602cc8b283b90df22f720e5c1cb008e08e4239821904b907360048047039a09c45918bdd0c1a047c5ec82f3087e28bc57b858107a220ea138c04704720a8425684ab0efa1c4c37f912d03fe0ba41388b86839b00bc04c82a10a2a15fc0ea40098392011c11c82a10952126c0e682b70a120f7412e85df0a5216fc004850b17ae155c5ee45bf893612a41ee8b7516de0efc2abc5fb0c1e))) (q (q (ReplayFast.packedGroup 6 0x1d7c7b785c71f6e3eac0c68673092605dc018859f01661b243628ebb0e1e1b3c397834522ca0fd418a818f0cfe034c3f98309018a286c1218cc28d07013434a8a930d061b0a06ac0d51d911b0e32183151ede12245e985c702260c643f9813714ee0d3c09b8a3f150229ac20683651086062424983e70d861d8a421c40d0dce1b0e3a984ff13ee210c50f46838d2a2a4c3218695062a12242238bd3147e1a0c23a83b909861fcc2ca82f3143d1a0e0c083191ce90f5e20684fe814b130c05243438d2a1a641a183d711b61a0c4878bf911f51a0e48485558fe219244788c010a630bcc46643d78d3214c40898489088e1a0c2aa8f3d0f063c7c7db83d7139d1a0e08989cb1e7a1e0c78f8f39139e3edc3398601936616642bfc2f321bd15564f48bd3137d14c68528699063206f4298813d02e6044c244864310963e140c483010dce42042ed8c010dbe3d4c7c98157059e01944fb81df242514c622381331f0a04f40b9811303121b9c36f8f93063633621a1c695068614c434c89ca8a630d0c4718173022614c40c4811309121b9c36f876d1f86431c1678699141e196455d4531827a044c24481730996190c223843b1f0a29840c483010c5a1b8c37386e90d32420475786df0eda1edc2e390271f86055c04a90c7070e0b3c18d802b066e01bc36187330a5e14c42bf8683141914c62cf86008a5f155429785310ee5238e34c890e8687190c24284db0f0a1b7c3c185591e3e1e043af89e3080e2af41a1922b013b025419c8113080e121486c9055070e11ac04e4343890a136c3c18f1f11ca238c2cf89e51591027604a81131f260d0c0ab82cf00de1aec367809d01812af624284db0f063c7c8fd8913090a136c3c18f1f1fb201344f2cf390eb6167c4f249e393c6105402649e5957a417a4f1c48509b61e0c78f92290bca2b344f188e115962792566c48509b61e0c78f91fb12152b2e089859f15933edc4384abd88923d5255cc5b10c3912ee7618dfe810b075c0da821901122bf404281212369033e25d84e480c7033c031434f8852060473a810908fe0d3c80a48ed906e29721d9c3b30b2d20de45b883711d928ae185911691df022c81448ed8d4e25cc35088ef121a2a2479e87831e3e23b44e481731f1628f2476c6a5145629d45448a8d11da2724185848d027a409405d8845143a0134935824315ae0a6413e827714fe150c2ee8b350a0d28ae3538a2a954712bc25890d2945f17c47014a2b877228a600d8a888c6f023c31b4929893e12bc1ec418581162dca00dc01b12e504261d881850196485200dc109003624a44e44a09844e0972494c8ab116d2106290864c803729d4084884114ba24a400d8a07951e06ac54649e788c62c52494ce7f1439239e6ea8ed3239921064208108914f100409b48438c9245f48d385b70b56427a3b2c7650bc6177428385b723251d963b28ff104f9210645b88378366490450e47e1881e0faa36bc5ab048e097a084ca750dae20dc48688e70211043e32186928213123426a8a751e7a1e1436f810903020c4473a810f0d52229450e410f8272297408788f913e9043e167815b00ca23fc45b410992e63cf43c18f1f14ba2104421848d13920e2409e8173204a3f6454788a70316025c08781090cce190c34985e50fc229fa47fc0d3215923e624088f78ade1932453c3010626229a473c90d11ce23be0c090d5116d23b634d8a8e91cf272409e848d12e6409405d830b108a0bbc50e926b04860a6413e82770a86233659a913b21bd229e7c189e6914b0bcc12192a2906f25cc48686d71e7a1e0c78f8f39151a28f441b8f8b092a19cc2cc8a1d10fb0bc486f46d794ea21f417a86d7143921f64b986a1121a20de79e87850dbe1e0c78f84d514ba28f4165811121723d2441b818902720c044e481711ce921ae29c827e8c5704f41818651247218ac31782cb0e6a1cdc39c8f3b1e3a3abc24b8f390dbe117431e817902f6483490b8f8f1f8615e402480272009213e1918f3b0e7211b422e8fd0909b098412c91c51c9120ee2e686510b3e0e949438759234513fe247806b09fd201e25c8fa08ffb134c14f87790c4a3c92277c42323151106277844111991fee208910a8fbb035421183110fb90d261a489ee8fbb175c87647d589420baa3dfcadd04ed1ea619a87a88f57127425080a884230e04108405b845214fc02d43f986660cd41fc81368f530ccc3bd81368f4f175c09b8afa8f3f131c8c247998566349a3bdc42307f51d5e92a8b4e8e97005c00681348e8f41ac0d143c788260ce41e347458236044449447438e8633d46f382ad1bc51d0e3a18cf7054a37923a1c2b3054e33ca395c2a716bd1c9e91e84b48e2b0e9485547098bce203a324c5e10c9248a2380c54f1f611be625c84e48db30a9c6b446d78cc21ad6260920280fb052403e46b38cc20bd481e44638532189a15bc303202618ec31e84630ca213240b98c4d056e4abc3788f390d5e485c2bd851107763b2a15bc173056d1aae1ae84588d2310547fe4683811a402a33ac65520ce19ca31bc16b02de051c0df41758cce0bb2033c18d03120554012817702ea019c74b462386461cd439e86179e863d7c62145a38a2616043a385a28c1b17e475845df826621f416045d38ba6177c6f782a31b31177e15882a71b19174e6fe8d8f055637b22e1c4730b1e) (ReplayFast.packedGroup 6 0x2c52106c53524fe2892042c6510dc61bb41064047808e021445e43c58606046c09d4047809a0f1447180850eda011c7b9889106060b4445640479ee61dcc141804711391dce3ed8890878b02141e288bc8ee33dec32643c5809a238c042876d0ca221fc08987951056224445688a305e61cb4257877111661dcc1e247718b3e221c90b88b50fae03843b88e83218e22c21e2c1130f2a224418888a30ca220ac45682f30e5a1fa420c83c5059e22748be85b724310f1619383c50e6a11b47a190448833171c2e688b50832496a3b9c283113a1fdc451476d810a027445f46339ce61e0c2ac84851e5e18cc226472d83020c44860472581c20d022aac5551171170645c81ab112114d643d89d0841b3d0c3ec820d0d0913c651c888714750b46318923b214d0216042809d11c62a6c168911b14f601340da8bb7139e05cc2788a431f9216f43718a6f246a23bc54244f1976e273c02681b5008e27ec1418451860605cc228813a808f1fdc02342d1813a238c0428a9b1226044c5db8795139d0216471809d176e021408d863117a6403c22e84870e6e1f7c1688651189a1a0402689c30b9a49ec4e3902313550b463188bd30912245488d89d102e63f240268a7d0dda1f6482f408591c602142788151036a14d41818c4d1fc21f6c957804d0c520a0c16880470e5a090c38787250efa0a4469b8d3905a634ca29ac04d09e206d488d8bb7088e271444389c70842139424e8fbb138624448e044f189e20c0c3ed8f85009a0a0c47d88e90fee23c2278cbb7136a01345db881b11b6207408984f113560b3c141832713661cdc39c82f31e3e156436f8d3f031a025403383bd209913c65db87f713650216471809d09e20134522911b14fa167c04282f3008d02160da911b076e35942e08085113634fa278cbb7013a2744026809d122a05cc265809d0876044c2448a611f0a04f40c486290c5a216c42c86e30dce1ba437686df0eda1edc3ec8fc302ae025433a831b059e019419b89fd201629c41bd837f07021dcc302853509e1238e04e8842919b090c0c080d3062209dc174827d166a150c74e48a1948a28fc1a7c1ab069d226e14189fc90f721ec852891490f7460c7c2892e90870c6435447c383020c4473a47b1a3ca42ba3bac5b722751d8e8e391308e5f39dc8be46c39cf60a7a341c31704fd18fe18a818105d915fe16489aa89ff005c0a29088898f111c0998319037a236c0898cdd059626d204ec6970d3202720aec5e5026e3d4a04ec04d09fe057418c809d037e131c297c89117f222b2263c3131aba0bcc451409d89fe057404e84c70a5d15564568175117914be32183190cce0c5c3498695090a136c3c6873f09a20604237826d05da14bc2aa927b115915564508bd31135131e04e84ff02ba121426d87870f6e0c5c43d81470c860c640c08f6f08de3e242e385db04da072c951812718021934179816b0a962c548578087098d14be13981470ef2120c1fb857322f113fe0ae88b888a33d64083813902d10d0e58a864c82bb057402642b9a2fe29da0aec69502ba027432182b9090a136c3c087830f1a1e1c3af8f1f0e7e1edc191830108a205cc7ec818b020e043408c84ff0cce1a4c2e385e517f20d3c41788311476103c1a18605146e152c0458fda89ff121426d87870f6e190c91485e5026e171c600864d1ea6152c2b48b35098f181420b8a1688a3121426d87870f6e4a3c32192290b8e179427f89c6861305248da42b982ba02742638695152605cc42488470c8648a42e385e515020ae451f811b17a618c47e48c4f08be403c3738a6b06121cdc3b6808b14ee49ec228842913ee0cdc31f42b98c8648a42f281370b8e05cc5408c010c9a3d4c2a5856914d6121c1b2840d0c0a1ec43d987bb0ebe3c7c79c87550571145e62580c2898f4a3c4e5415d82ba02721a1c7c306ca10343f583ec82bb190c91485e50d2a0a0c947815d04b60d0c4fb8bf913d90d0e1a785c70c9a3c0c2a58342869f2a4c5fc8a42868705cc1a18bf9189e29aa1a1ca3f147628dc24284db081e0d943c087830f0a1d7c78f8f390ea60ae61f3914d0311096e4e58177936a273c0bac11b21c5057632192290bca04dc2ed8c010c9a3d4c58a88410a3a096c4f5409d8d32057404e887e82bb02740ae88b9214a22420aec6670632070408984470c860c5c34987f3026e0604872826d254605d40ae813319c2336418d8cdc82bb190c179829905723d4c66c8e3f02b9027634c8343013a0d3c02686431ede199c34a87f30c92176c09b81770236131c48084630a0e2cd451144c782ee046c32187f3090a136c3c1890b11f6103c2aa89e5121105de32187f31ede171c34a89131e5e121426d87830ab2113428b8f391e3e1e043af90e31f6e06340c486730062124c0bb85990b3e02cc3648ebb068a0fd447a857f11f90d3e1a1809d121d0c263e183a50812167c263843b0dc61ba4376875f0eba1edc3ec83e70786180c2ff905f0ce6116c1b3850d050614bc3148774813b190c34a8f6f0b8e1a0c79e87810f061e143af8f1f0ab21b7c0268309069e29ec0c787f3013a2a1227fc64d081e426a1a7cf3d0f0a1a54321830910ae1d4c18a866703023dbc18c87f31cea176c1a78a85027229bc20790b509fe0b2c4fd864d13ce290a184c3691e7a1e0c2ac80950a2e044c79c8f1f0f02)) (q (ReplayFast.packedGroup 6 0x145e18c86431ede0c540c0866709864a3c26980d30d121f0c23a814d096a3004053815d0c9a38fc8b5827681ab2e2402380d507721a5c0cb84c7897a034c08483110f5240e473d814d00421f4c47f40d5808e03541a7928f0772065c33688791f0e0d5e0918bb4869f0c6494786a8865f43e407e87c285bb3cf426d848b123d0b461e8826081ab011c06a425b81920ec41248e92832f006c55f40d586321f0c23f80d5026e052c0a681090772008451480ab86ae1fba04ec487080a1d3a04dc2f30231021e09b90e880cf0b743e14047808e1a8c055809d008e021c033869d01360d3c18188a105a22a4a0a0c08b2379026e04d869d139d026e336825a80cf011c35180ab008e021c04d8066823343a40f090be8137159c34e809b0b8222f204dc30302e61a742f4831901360cbc2428e731e961e5c42988550f021e0c3c28eaf032e3c7c3a9908b1fb2062c09c81430282041c08c8097098e05ac3ff800b13f6019453786d10442145a197c69d1525026e1818173099210ec0d58c4d0ca218b4957884710920adc3ef87e31e3e3ce435786f70312485c04d857b032a046408683bb0b421fac19787a48acf272c73987831e721a7429a454588223f3229ac9cf0c02485a055c09d008e021c033869d0155064e08380088157274405586a315362a540ba88a081571a8c7c489d102e614d454a848509b61e043c187851d5e3c7c3a98fd910ba27f408385450b9e3d2c0c9821f044204e445f816b0ffe01d40558a71150e102c927454590ba0c0451282f30486469412f8299064616b42ad864c8a6b0c6454a8e730f063c7c7ec810711f2131e83e81bf02d10c8e32286410b5906362d890de80cf011c34e8047010e027419185350a8a39cc3c286df0f063ce42ac8f1f0aaa273c46d881b103a26ac90b8113012a0b3c0c683c100cd0c8e04e8047010e14d42a284d51ce61e0c2638f390aaa273c46d92170b3245f419144c789aa131c2aac1ab0712244a2a2c09d008e021c29a8047010e1a8c2a289cb1f0a243a2a2c303139514d63518534810f011c34e8086888f0b244fe438d93ee0b2451f43478f4e0cd48548136810f011c351838d0aaa0e341a3809d117e1c9409b8f890682111c50f8e730f021e0c3af8f1f1e72288c78c80bb026e051c45a906b024e05ac0328087116244648288493152d111e1a08f8905e641ac0938772871b22ac1a3c0470d46011c34e8047013a15142b3844712260604549831914860d1c165838d2171111e223890f02ea23ea223c5670ca2111c09985e90632044c244882b147e136c3c18f1f0ab23ce40c68095242e0cdc1e085991d62160c0e08cdf1e1e335a2c1d1b11471159e54d8567120605d4497456789122f4c5224545808e0c643e1814d09020c44297846f01c204dc82782798ade183c2b2855b22d63a7413c84631e7d14be18c87c3029a0c44069904f097715bc228c60f0acd113e17988cc868f0b2c08991f5064211b41a343c585f2130483485b31cf2169c7bd85630c9908f62a08e9e841b04240104047808e013204fc263045d011e023869f013d07ce093877c8157035c03f8f991de607ca04fc09d008e08343b6809f015614bc45c40ab8cda0274055823d02e60c0c1e2848512ba2fe43cb8f4d0b92172c2fa882f10620a0c32b86330ed627b40838366878b05cc51f83c51f920a0c37189f7143e48d473f8a8114ee408c2de8a6a847b272c2428e730f061e3478f85590e7e26d408d8fc924f63edc226849313560cdc88380892016271c4e1844f20322712055c9d1148a2fe454a409f813a011c106876d0632027c0df88bf117239cc3c18f1f112211447ec8283020e228c8fc889c813f011c106809d0eda027405582f905ea0afc11e80d70976090c2c184851ce61e043c18eaf1e3e027c0b9895d06063f640c585c70f2e422c083800904f60a0c09c91f9248620842a28e76813f035c1f1916d13560a0c6f08cc5013e431493180c48b07090c11e80d707c60bd44e5817323061fdc4fb82831eae3d646f08cc50286499225dc09d0156287c2428e730f021e0c7578f1f13660c0c7ec87972116041c8578367827241f217cc661251108f617a82f9090a39cc3c087870ebe1edc25d8e7f048645b411e8303246a1e5c14189f2847b271c40e89ab138a103c2e682830d723dfc7778de11c12195c1b38511047912ee4d9923514350be650f824322da272c54089f70b9a0a0c7ab40ab952a02ac73987831e3e0bd42238a251cfe090c8b689d113fa29f47ec8283082a041c7048e01058e112420f84ba8157121417a866d0876289473f824322da274454389fd14fa05cc207828320ee1b946f08e090b06188432d80ab05f11db64558341017603843b688be8efb0bf43b9c1e1058d0836023809d04190c8e85089b2841b1a7c106877306451db645c813f11690c8e3b6877d11b60c0c4878867064521ee181813a8efb044c3ca8489139639cc3cb878306023c7c7d581711d0e26ca3b6d27f11e20c643e1848102720c4493f818109121ebc37788250eda28423b9c2830ee60c640de887b0efa236c5fc890e8efb23c4474877d11f521ee22381130f2a21ec150813313660bdc66f487b935626cc4da877d85ee2fd23b9c319030249fc18887c3215e04e424088f1104a287c85a876d059628423b6c66105ea118c174864d049e) (ReplayFast.packedGroup 6 0x167c48445838c86123479e804d0f061e3478f875b1e721cfc7ec85bd1b9a041c7b589f11c7e0faa20cc9cf0c8648a42f285c70c920afc4e68c010c9a152c205804d0832238446c8567881e14be91f91ce8833123479e87830f1a3c7c3ad8f390e7e09e42de8dcd07d226ba205c6430c9a48a42ed89cd18022c521f2c15900ce0c641f283ed8d522a0c321864d0a3e0faa1f2c319037a1aa432182bf087e0134324922907d60f942e385e50f9638fc936890f14ee27dc2b3828305e6078c6948e211a850f96321922907d6171c2f287cb07ca15ac8d7858314ed0fae600834182ba48a20acc067008e05641a041cb9392072c486435782e63f8462682b705663c521a0c04700ce0362162c10720f9036654480d90c86006c54692290b8e013420a859f09ba1e1c3db90070bfd072e09e86711479056634b8a8901b3281c4e4406781b21a7c06c804700ce3dcc45e86a3068222dc0e5887f115a013408882cb0b820c040ac88b3110e22d407082c482b321fc4568111096e06042698f67083222c424782c50176038445a840d06ca0562162c4b71cf643e20acc65107da0fac3b086db058a05642368f94839737240c08f05025a04940268311039641ac872901506ae22cc44388b509c643c21abc24d069f060490343418d3222fa06ec69d009903660338047116e036445c834101761c9409b80dd0622051c21f84d306320d5c1a788b511660cfc20385c709ba1e043af8bad114622c431b917b22610d3e25e87cb068202ec3928137028e10fc0c084d306ae0d4c45a8707090622c41b1840b069d145e3388a4281b3019c02388b711720c640e087c302723ccc070813710fe19c445680d9114511460c081ca81b30c4479980d901ba465c056444f9ee205721f4c43f0f9612f474e928086af048c094906a869f13743c0834f0f050d4e3228f7b1d3a40b21a7c75f058a0fa219fc4070b2a436a162c43f09260e8c16284b4833b170c74f8541090505fe7d0866b1d3a3dec90040a786a61162033cbb7014e011c0ce8067069e0d5c7c391110082060419f8147034e440c091817f00410d5e1a78f872222010418c84bf067e034c18887c31cf6053435990f8869f0d5c1a7867f0632034c18888ab0f8639ec0a6844f0902193422886a8889f19fc23f90f9093a12f44848843106a1dec483890b0eee171c74488f086af145c3f8844f11e10d3e455890e865f075c8b68afd237d09e625081711f39067602380a7033a0544033831904f20d3c25f832f1f0d0d3e13c80671e7a1e0c79c875b1e3e12340a8831901a60c443e18e7b027212040a68671148643e425e8a390b7a0d3c026427980ce09e419f82f506ad09e679e878d0e7e1e1436f848d00ce19fc0a8831906221f0c240814d0a5e173c167864d104209e435445cf863205443e1814d08fe04e418880d302b2056c193810700ca3da48cb90af009a11444f5806b237a285a297c8f90d51067602380a7033a019c0a8852e8b83477c06a452f8632034c18887c31cf614bc25f90f88a5f053418880d3143e090c13e827715ba14bc309860b14124102297c67f10850d5e0c0843f09a6198429784bf22223b7c740419d9096113c50f41979ed604247d240d59e760c84236845d1f69019e0cb806703020354486406782a20c6454480671479065e422844f143903560d3819c814f2edc06a8047014e065c3368879151e3e1c1ab8f87097e0c64197852f89a612fc0c0843f1f0e444402082f920d242342c491c51ef6141c25dc5610c99065e05380d5008e065c25d88ab0a5d165682c84dc8a5f2a5453e831901a60c443e1813908fe053448a86711426090c13e827715ba20d45098a4b1d12171c2eb8777149d12ee2ca85170a5d0d3e25d864c832f03540538047032e2a5453e834f0b6516b620a85ad09b9019e16580668b67245454d804d1e7a10542d6c7831e3e1d6c79c85a6832f065c5608ac3157e10542cf84dd0f061e3478f8f390e7e19cc7db859514a21d1493d8b39141516565188873089d029e34a8697014d145e0a381a71891029e28b80d50b2a170405345a78b3e16cc33940a7a51e0c643218f6f0b8e0c5421f84d301a61f0c3f98649014e176c2d3926d0c9a152c95085cf0c42180449891e50b59180620a923f0c01188649389210f6220a22e7c38d125a24ac492859f0f6237e22e0c5c11e7a1e1c3db86431ede171c18a928f087e134c18c80d30f861fcc32480a70272169c936864d0a96173c0268601882a1ec430245cf809a3cf43c387b7091a1ec43d78605081e29322e5c3fb026d170621f8a770c863dbc2e38315251e134c18c80d30f861fcc32480a70b4e49b48f285668b4f199c18a86431ede1fcc09b80d31cf6169c13392a30c7e0bfc14f91610f5609740ec90148b4f034c73d8277048609348739015045e3fe43e245958b4e16522dec4150b3e21c42d9cf551f6e0cdc3e345a79802190c7b785c7251e22940ae8e3f0b4e23cc51185ad809a167c20a90af19fa13722d3cf3d0f1a1cfc4f58dcd009916569478c010c863dbc2e388a50fe6057453b8e3f0b07243c2b3c57b0ace288a2bdc2cf13ed159e519859f215e0c9c39d87b71d4228b228bc0d50a2e130c18c80a78c863dbc3338315251e060426980d30d1217843e18e7b08ea12d42ca80a705fe18fc14f827722c249b412e82290c99))))) (q (q (q (ReplayFast.packedGroup 6 0x2c443778781017607cc757908b108a27d454781431f120a0c91392350b8e29fc1218bed04f249946984279837e107c921922514d1036609d869513920134918801b082a13743c08845151e287417c9227246a171c06c8a7e83573e0c486413b8cda21bc34a8a891396460c7c38107009a2a5409d88b9050627dc7c38a1f05ea0cba06cc72f0c8a07dc2b19122815702ac03380d91172224434b81aa83373c7c8e540d9808e019c05580d91122066c13c8842835722fc0d588bc84f3190c02688bd0b5a22cc91485e51ed63d9c08390a30a5d066e05588b882b33e0c43f40ab8156066c0338279056e05641c483e5060605cc1c281ab0f220eea1f2c48120fa041c18192a50c720c0c0b98a931e2a404a1c4c19b02b202ac13c88f706060e240d588670777290c19082c913f50e2647b8385871a3f84549415981560e14223806702b202ac34b827903360adc24c86410c8a11f41c4814107ca11941dd8a710f96171c2eb8a7d0eee2a1a1c4c6410c8a15941c44499890215c483e81071fb229c478f848b2039111e055827903360e1434b844687130f9418c83010711111e47b844687cb05cc1f243898f4e0e241ab85071d3a0bfc127840a88cb0eec42e8afa888f05cc326855b0c1e0eec1f2c7910642111c52243bb86020d5c5124389826e108c1fc43858d2e2a520cdc06704f2056405582b70d2e066c4e542dd885a142a0cdc2dd13a20e144e789b50ca215fc0cd438593a20b7418089cf070a1934328847d0c7219140a089c30916136c3c08f430d02171c1ab89b2870b156c4d9860f06af090c3b142dd93a20b744e7856f0c9a18e42b88f450916270a16ec301103e15bc044823503ea08dc32684810c8215c40b58123025239c40108ef30212093476287c905d90ade34b82b68573101481842b7856e0e2415c42b7863206f44e589b511b6123408882cb1e7a19c47e387810f0611ac032875f1e3e3d3c7c589c70926478213cc15900ce02ac34b82790256255c54182b705ba3b141638357236606ac1798a2486af0bcc4d942dd811615b48308140856f1a5c4ab89cb0bd22a4c8c1817309962a54423884914ee194415b92af0fbe1f8c79c86f7242e422c1dd846484f3056403380ab0d2e09e41ab831905ba0f942ca81ab13fa24541678f8321ba0c0408383851ed10f962b8849885bb16540b981ab05ba1e0c78f8189122a041c7c18f6906020e168cb8a2486af1a5c4e888db1e7a1e0c79c853484f3019c055869713960d5c1c2918302e6386c13c43858af6243a1abc319093218e413cca93152a243c328838481570c6405586a883d7041c245908481570134321806702b20f9413c80ab06ae07ac2818a4313f649ec39f878d245213742f2840f1509140e2d685031e4e145c2aa927b0e6e1cf478f8f5f1fb21374083840f0e0e29ca2aad03313e1145e8198a388a0716b432192290bca140c28b852f89ba135c2078a668a2f1e0c3c68f1f0e7e3f6493d81071ed627c2281c6432452171c51b89ed082e153c29741eb82b20f940f5827886af0c641ab86a889ff3e648dd4357809a0d5c4e744358252208a205c2e320360ba21abc1eb09a210fc324864324da48a42f285c706260d5c2d6864d0a96102c7b589e10ace26ba205c129024604dc87487b1081649ec4d5440b8e761cf43db8f5f0c0a135c20789df206627820f5c64324521794324831309a210fc0448f031c7e13fc0f58f6b08b210d4205827301dd07ae0448137087e04a4874850314da08bc0f582768a07057c07643578c8648a42e385e5137a16b420789bb09ba40cc7b587810f0626e4083875f1e3e140a055c3e500ce02ac4e5851714a60d5c562451780ce0f9405589cb02e6460c5498a3f152a3f8462687db056602140c440ab809a019c0ac83e504f2272c5498643245217940b98a3f150202ac4fb927b0e6e3c7c3ad8f390312041c7b5851714ed02ae32192290bca04dc54085c70c920c4c268843f1e06193427f8a6b0a9610341b2845b0ece29dc50f81090156090c01090e91f21145e20485a688b717fc80b87b309221f4213cc31904f21aa21c4c45b071215544994389871204f43388a5488b706ac48a81ab027a19c452242b98572243a20cc30315210d5e43a887706ae2b1a15cca3f2306491213cc06707ca056415c845b04f2244c09e851684f301342c1864309a2273432492290bca242c20784dd0f063c7c3ad8f3904f2169c20c89088b07123409e8f3d0ce21e0c78f875b1e723f642de81071ed628e222dc2b9139e013432192290bca192426889cd08b6238420784dd0f063c7c3ad8f3904f2169c20c88de88b7192432184d1139a123479e87831e3e1d6c79c85bd04f2271420cc4d1097a47dc1f442b98572272a1f6c2cb091e214215cc1730c86243c026813d245217942e38a3f15023e2c16586dd0dc6116c247875f14d63d9c15c43e582b20c641f683e488173c0c762822e87d7190c1f543e587ca0564033840b0832160c2cac91307122a6a2c1c1ab122a06ac79e87830b663c7c8e58a7c8833273c46d804d1e7a1e0c78f82790f1a1cfc79c875b091a0afc18c85bd1b9a26ac24c86450c82207c1f489c48817019c1f281590832160c4898583057e3cf43c6873f009a102c6e689fa8b0701342c18643057e48a42f285c70816242c47483eb081e48fc14187cb0c06) (q (ReplayFast.packedGroup 6 0x5fc0a8838d248a20dc18082f121fd05fe0d08189008e05f452f817f008e067634f8a6282ff13340a88173008e194451a8839071a49147c58a5d06021b8c376843f096e1a8c1218eaf0fb2013481386730176167c87c8f6916d2296407e818306aa05fc1a58353033a29b4140418983120c2450f4245848a1efc13e430986120bc40c4832f145622e21c4cef300423a748a7432f8312243a184c32f03131a7c0d086a70766011c531817d0d460b940b980470ca222bc026911b14b2167c33987d70dd6011c7e48189249a29720d0c1a10d420e240d042bd913e01ac46041a186121a9c0d08a3e83633a7415e41a186121a9c54981b106121a9c4e581a115290c36187830c834322e4328882b106e0c3c0d6819f02a206840978039201906860d690d5094206841988454861306c419782f506120ece0238a3486130c240238a6302fa1944415804714b90c26184817d096e011c35183b3009a0eec92488ae8777011c1dd88c1153a39ac54f83c5881220ea1ddc047077639ac45743bb808e296c023925914b10ece02387bd115d0e362448bd287131a7c19741b18362287c0d88385808e1a9c50a41b183620cbc48781a913950d1e2a09130865f011c52f4309808e298a0d8c1b10d4e3dcc17ac047138106c612182e515460c2c17890f705c6236c0d890e10ff90b96023890482fb011c532414b829605f473a42bf83ae0bf415f42c58b9a1f8215fc5df23f106660cc8482857b3c4417442b9880e1ae201ac0350e910ade1fc8bec81570ccc05542798cce18fa125c0290a8d08661e08580839719a423141b9906e25fa0d5cefb073d04668d282f304860a5c08c827c832f04b441140738b9a01cc74d4155885a3afa0a1c5d104960eca09dd0790e7903661d282b8815713e42828346810b0ccc19a88a680cf3dac355404781561a8c055804700ce036409d804d010a1a6425b869f1536050c7e7887a8287215c14189fb117a022410c81b51fe605540b640858d3212dc7d48143117e021445641438d3212dc7d4911b036a0edc07f8143010a065c16482831a7902160b98c4d1fc202148fe419793fa022483290631fe605560948308828713c4522413b809a04ec34f89ce82771a644e88891036a050c2e240ff836a461a06cc0ab008e03fc06c869f009a1a6409d91b91536290c20c8912827705547828b69020e0cdc0cb813a82ab05cc7828f67020e06240428a45122a0fb453840d9809a011c055806701fe2da419b8f05020e1a7c18c869901b217140dc8155032e2a6c3ca8912832f05cc0c486e91e3e1bb4042875d0e6e1f6448a8a7d1b9a167c4fe8f550812104c0e541559e0a041c6e48f6702aa2a6c4898a6f0606123c30482cf13f609e45a541559ece3c1408381731b92062437186e71e3e021475786df0e6e24545388fd51b9a065c24789fd210e3f0c57e8a8706360af42068e0081b33c14083869f0d32036445e813b82e6062445f8085860602143ed40d989c63c1409680d881ff02ac34f804d00ce04ec02380ab056e0c642e281b90d3206ac4e788db136a194408882cb01aa26cc1808155138a372425b8f0521f203f407f82be82ab167c4439217138e1f5c06b86e1241e055215fc4b7087e13343e58f6702fe0d4c536819d22610ade0d589cf1122050e210842f0856050a09dc04d00ce02ac023813b0b8a0c640dc86991e0a37244e889cf11b60adc4e2859f242e26cc3ec82f30e7e0cbc6e689aa856f3c1415b81071ece065c4e19087138e103415f89ab059e01ac5dd42bfa09a0af457e42b7850626ac4d9827985e60cba0d5c69913a104ee27186991e0a04b409d41439386271c92c89c48277224406ccb69084210bc21585bf211a400c27984f50e11011e055869f0156019c02380d913921a649188173151a013454787db010a062414188b7020e08644fa40d98156011c06c8699246205cc546804d121a2a3c7ea87db05ca1bc42f78f39242d03660338047139102ae055869d00ce02ac02380d90276050c0d58f87020e09e418192a484f31a547c38107009a29147ec8f1f0e6e1e0c93d84dd09ae27f445f840f039729c48118a86835719847c3911100820cc425f89b31cfe0bdc121867d238a16a48468f7b1e06079485f41438d2a3e1c4e58143009a1a5454a91831f0e041c0d5838d02e6386c8fa41ab8d2a2a547c391110082041c0b98189143e22e43718e7f05ee090c044923520923ab47f68a8082872a548c18107121e17041658a3e8277036434a8a89003627240b99231039601343c8841509ba1e043c18eaf1e863c7c8458a3d151e04e4233927b1f6e22dc16289f481b304ec34a80d9028606ac7c3810708ae09e418181731e9a193c7c3812d1bea444425f83190dde0bf435a8fa3211a47142d482f91cee3dec25d427993fa245416790dc8357115c0d5804d11b626ac79e8283059e3d1a0d5c4571f0e041c092812d1bea12fc15f83010cc20bd483488db135640f48e2848d059e3f1c3d1806b0272270c8b789b30b523dea0a1c31908ae06f40d581431f063e1c09684571bea444425f88f120d20f142d491c520921dc20d5c14313a201347c39111066e04b422b8df5097e236c1e2848d1e7a41a482489c50f06166432684150eb618e48ce85ae82870c0417a8d5c81b31a5409d80d9139248c40d5804d2462006c18c841509ba) (ReplayFast.packedGroup 6 0x3cf43c18f390ab23c7c0238f8b03a219440bc849314ba485c52c91070b3212f48d58a5a85cb0b940cfc1ad255102ae32b927f0cae229432b830f04e213542df81c10cb60c44055824323aa067a32dc4d5061e1aa22dfc657061e135418887c301a6090c2df4657808e0c3c50a463f820e0b1a31bc027206918ce01390008c570cd4878462184e23efa0cec047033905ee023817a8c2f009477b402b844600aa0a1c66b0285182613891708c0f09c48b6460584e242c2161c27105850b1e13882c6858309c416042ff84e20bfa253c271094d17968ae827115fd1706138929686a711cc1a945a380721d5a295c3c10b450d0e105870a83db07b441341cb83960d0a187c52b061e469414b82430b7a038481c85bf84fa09dc0a687f715b90386070813720d516f613891d48a5714ac45145838cd64242295c30f035a0bf6138832a85f725bc4b6877712e109c62df827105f60bf450a448f8b6210b428b43bb8776297a1c5c943008e2772179c56f0c3909c6179858304e10bbe1b2838a84e30bbc352827088bb0cc47d2441da42e1f3c30b87d687db2764023893e876f3c7c8fd42ef85de009c1db86a88777011c4ba43b78b7e1a6c138438b9eb61fba1aac04706a9029e09680a686ab009c4ba431f867210146b7419d919605ee165895e82b7011c142415793b6011c4a040ff8776260a06ac05300ae3a9a013c0cd0d3e1a6407f80d5004e055c0238bb71281055e06a8157008e25ec5c485c082af03540238027126d03fe2d380d480e712240898156804f1a6406a80ff00e6009c039813d01aa03fc023818f0b7a01940ad8969059633c44cf819d083a167c0bd419d808e25a4165813d1ece479c4c58321091e1d020bdd1e72301009e34f804712ce26a4165802682b7063c1f640ff8b7e0352039c0730b0203562f2819c80e71a7c06a83550b7a01941db808901161a6488d804702f6259c4d4899102b625444c4830305920a0c209854f063e01cc39c89970ea603fc4ce91b7090e0e2a0bdd11b008e2edc295845d126a24e40bd893a8a57011c4c98953131605ee2cf82830826153c0bd860688bb06d488d86510606117421080ff09ca127430281790f9e3d0c29586848c0b011c4b0894914ea0b241418631063e3e9c78c445d8ca2011c22e888702f2258c4a587d905920a0c7d6445d808e25844c689490b9a0b2414189f882b7011c0ad43b78b4e0d5606a819d8d4e17444b540d586aa03540ce835586aa1a9c34c859514c90d563108605076e0bcc7d7911b0b7a022c04485e90d4e0194304835512d615ec90b87cf0fae3d0c3aa9013128a25b44b9896f08ba104c3804245848a0082310c4b71f5118463538583142918260238a148c0b1a9c30145af8b5e224a301c889008e22ba300c8c1008e222a295c5c70a5516f62de86a712d61a6435385bd09aa09c40bf45e58d4e09c22e8c4d50d3205fa0cfc19f0e8d0676353819c8477325c6ef800301323b1c11d45cf808e25b22e5c04712bd16f606a80470d3216f42d3897b1712446c02385bf11960fb6023895f126e200c40083ec8b931734468457b808e15ea2e1c047050622122dec69901aa011c35185a70b7e01345db85c312f505ee79c817b0b79170e2d6804702f2221c3ec873f126e257c4b892390842035c46581b501e517062d68e6b008e221c4b845bf85e6160a2dec04702f2417c4b48631133d16ce02391e682f7167c8c4817a8b5f011c441441d808e264c406880b12760fb44b0433b866e05ee3ad8f391ea905e62cf921682b73dcc4a040d58d3e15fa013c303027a011c40a8813212e3c74190845d0c7618f4249849502f205ec39a87370e7203547579235092e1d6c36f920d132e171c2e4815b01760124013841d240a40144c4833b132116b6023896e8b4f011c4444595808e25ea2c1c04712a9160602388ca8aff011c4bc457b860624da2b3c029043a0e0c5a4824a8aaf063c0de455584a63ae22a9c13d091a409227ac4f51cb2318c1c08e4e897719743138e76866b0ccc19a85ca80670e5401e85750066444c865400980122eca112c4bb1c0637c41128c50842b08546c88c51043a380a2a3c031249515060de8d64888f014c3e64091807611541cb84370122111c89a4535893e3b72297c49f2095145e25090728a172adc02389a08a0714843e04203985a2f42100c20112463742100c201040636146d64201987e080462e44f589ea39441c18c6089f3026405844f586fa0dfc63244f182c6120a265c015001e024a0d2cec50aae3b0a05cd015034902d602183de800702d400180b88013002457c44c997ee2f9c2248b24897f1c3c92e44bb8976319410f8e328977088c1108c5c842b085461f82231b75085610b821518c90d761bc835c80570e0401544998bea0132223c051088d11561cb845488cf17ec51382890d5a447a0f7c20903dd1196081848288c700a4867824a88af0e4476244558c221062015c02b0a1a001c3d08552843300c41e082191d7a02e2223c0e70121106629c822d1fad0fe62448a7887db18ac78c8fa724710f9676a8ecc877747fc4c343858b3e25ba1aac95b211e2d2a197c3a50b9a1024184c4c90d5e1d843ef928507cd0a0602389ee8343042409184fe831305147ef417f82fe0e1450f417f831205fc3538a3e831306240bf86a70d422a4a0c4c1a10312))) (q (q (ReplayFast.packedGroup 6 0x5f6209854f117505662e68308822b029c005817900fa0454185824321ae465c2de82971ed23d8404382bb1d5a09f487a84532229029e053807d037606dc4ba40a792f201f434d8179014e0c2c551897b048620144b7804d023245b456b85c7128a25c40ac8f310a9e25b2053c07d037606cc05388371ce61e0c2ac81d1119505e608a807d0fee0c2c08490bf21ae078414c829702f2021c8f28add0a8600642984115822a1a6c0bf811500fa06ec0d9817c822b1a6c03e81bb036e06cc0ef8965134a23544d18115014e20da08ac651243604520efc07d037606cc053807d037606cc41b8e730f061564465897903a307444af41bb86160caa043c0d7010d06c6026841712d905f6053800a827b158c90f41158c62045433740fb8c7e406204fc1d70bbe16f401c809e817f17dc701407d8d4e01f204ace9d1de60084173829d0361021634d817e80fb01f43fb80fa80fb01f434d817f111101f6444800b015601f404280be80fb1a94444800b0d360bc407d92410616029c86b82430ef201f414f84fd0a0a025409e8258812b140427e809503ea179c898407d803e2ec486b824303060514080829d03ce160c0b581b11ef601f4278413d83b607641c440fba4820ca4353888901f605f445c40fb911249040dd88b900160c2c04280fa80e704f437986df00e5077617292aa839702ac0bf4187896212841ec417984860d5c89885bd03f105de3bc827d04ee150c56e926d002e1dba00ac01d002a003c948412da1f63bc487c40fb848643dc7b08ed304b1029e178830b21fd01f60fb834680bf017c005830b1f1204ac1388fa915060e34053849f066201f481e40858616465c7d4405f8d4a1354055805f03760c2c17e4069891a04f490e8f3c80bf09c4185800b01561a6c034812d010a061c127805f1f3e0b047b081df066203ea02fc30b030e093c14c85e505c20b7c02f8331139a11643258aee80bf0c2c02f8b1515dd021618581f502ee099c126824f04ca02140e58fa50c0a3dea0bbc1f504e243dc1718f611ed20a5c198804121d23e94779903d095e02a2096c271025a3e7c94c82c0825b05dc0c38299052e179416f8179058e04b40ee84bd0fea1f2c1a983e921d221ac32641dd8156083c50c854b0c962734874827f0b8e0564026418784e243dc13b8f611ed20344065845c82ef05dc133824d049e099404281871ed6065c3e5812503f2427c310418784e2061c7cf82c10c42114c5e0418784ca099c042824d04e210fc14b85e502f20b1c0968fa503f2015493689eb0c9608920bcc2bb0a9905de138843f21ee0b8c7b08f69052e1794198804121d209f42e3854315ba49b402a863901de100c26e87811e864114512406984e20c2c935919700d23da20acc415247e1a4209fc4150b3e13743c18f1f1fb2041c19d8458826f10540bc410d84c2097c0f18f1081f73dec0e540bf83764902005c837017e2fe407d800b115903ee05f883717f2002c07d81b32482284207dc837017e002c7398783076e23ea05fc6a1001620dc0558176812b037c1d9405f861609c41618605058e0a6414b81dd207a43a403b81f50b8209fc13b85392125002e352800b009a017c35088bc80bf20dc005869b117e131c739805f1f121e040b9843b09aa131432887e90daa228c1d1926b04860a6404a88b315ae22d42de80bf0b8e036c21c40bf8f0e1edc3c08f43208a402434840959ce6228c3c08f4302e63abc14a83010fd21f9c3f28271077216f404a8765116902560b98e730f02131421d86510daa1e0c79c85090ab23d0c24283a90b9a04fc1d39045017e043202fc1590602135405581bb1616228a005c30504e220dc0058a2b0d4239cc3c18f1f23f6244a005c27114560c1441b869b0542017c73987850dbe1e0c2ac8f1f0f023abc0b98485008e216442d891502263e0c09e8369204e061c04a8387060e18a401880970e621ca407d800a80bf20dc739827106160cac3c08f4302e610ec26280470ca21b542538705074649ac1218297026e046404d916d0b8e479456e904500c2017c31c8483094a12b48694137a4d60a5c18580190666004c09b813101ae100416391e503ae2b72182c271145602ac18286a1139d0c1641b84850156136c3c087831e863c7c2ac88db02260da404a862d0c523edc196830b0d36011c4e8881b103e26cc935824302320a6414b85bd0b8e43a40988685208a479416383050c7a150c0f187310a0e15dc3c944c781562242148c2b119a903ee14880fa821b18f431d8793021a1b2474785470899124e08d901887670dcc42f40ab815605f402388ab115d043608691d8871b04ac54189571d8a0b1a187c04714b50b963258fdc8353135c20b854f2201067e2f58e1282fb06a4055c17d008e22bc350817d117a067c79e87831e723c7c0be80ab02223edc339859910fa228a055c17d015622b215cc43f0ab905e683d8178833f21fc0bec3b3033e05f433380470c860b940888f3d0f021e0c3af8f1f1e72060434a86971ede298c02685c7071a3e2c7db8a5d092619cc21f859f14b212f47b38fa114ae0fd452d417d82fa1a74187417d833e0c3c02383b305ca12340be8a63214e194452e87dd14b6131c52c82b9142a171c12180d3062209f21d9c0ab033e0eca187c2e5033e011c0be804d0b7e0c3c531927f142916fe05583b2861f) (ReplayFast.packedGroup 6 0x25604a800a898f435c00542dd85ba002a168c2d10015005600a800a891f123c0054245848a002a183c3070015050e0a1800a897f478c00542bf857e002a25dc60900150d5e1ab800a894f479400544a58fee002a237d19b0015046608c800a88d3181c0054305860a002a17fc2ff001507ce0f9800a88bb1cb4005418d831a002a229c6d700151146473800a887316f40054435a3f2002a1fcc46900150fa66ea800a879749f400543b7a486002a1d9d13100150ea68e6800a874f437c005438da17e002a1c4d1f100150e1e59a800a86d342f400543539762002a1a8ce8700150d26744800a84bf097c00543478b56002a19dc5a90015095e12b800a83b3076400541e183c2002a17bc2f70015094e129800a84a309440054247848e002a0ebc1d700150cd62d2800a866716c4005425d84ba002a198c5b700150cb62da800a83b7076c00541e383c6002a12cc25900150926124800a865716e40054329909a002a086c10d00150c9e93f800a86470a7c27b84fd0c8215d4326431585e21932186ced5097d0c2e29491048613164c12d401380263c4204ac01301290436009810c81b7004c06d424580260912183c013097502e600980b88233004c08c430580260c8a17fc0130ee902b600980ac85fb004c1a942f180263dea173c01320290b96009903c85c3004c94542df80264942166c01324310b260098f8c8583004c58a40a18026028215ac0131de5068e00981a2855f004c2ec42a980261972148c0131f490a060098f9684ff004c331427980263a72130c0130f1d097e0098e7684b7004c28340218026008212ac1450905090e23f8fe684770984005420d8486002a0dbc34905920b34482418593a6011c49d413586f215d202cc01308f611d402c8ef31d560082022c045026a007417f8257004e2a647b584590a460a42022c135003a009c12f84d10476011418a8f13251e051c237816b0c8619347b7811f05ca0fdc2784045802608ec12f84d10cce04d400e82ff04ae009c12a82d305b2190c32686930a3a14e408f8587222a141c76f829d008a06fc0db8185055e1e620c2cd5b056a346a022c0130a7214740c2816b008a05241064255826a007417f825710d908ee09a801d05fe095c138802704aa06f411d825b08820aa40ce8d1a84b7336c66e82a319a908ee17f8257004e0b4c11d425584be04d400e82ff04ae09c412a825b033a356c68d82b5036d096e22081b684ab007417f825504f2199c12b8027038213443218f6f0026161c0c0864d0a3a14e4950811f0a0e3b7c12d829d04fe15d43c580210106011213fc01302f2011480a8450847706f40db844110d20ad41578d5a836f06dc67441b9803a057e1408944826b04d400e802702af3c243544135803a009c354801304fe14e4138851d0b0e141c32391150772007474e9141023e0bfc12b82551ee20b6476f87ef245e04d41e983cb253904d60808271026a00e4099874b0a72041c0ab857506ee08bc2418273028e057c07888b70b5e1804444804702e6313c4634157804e0de47818157208206e402380ab118506e615581b9111a08ec2e1894d21c6269a11dcd8f1bbe37cc6fe8c970a3213e20abc02702ae0aac11d81b9129a0b044a7850a8583438c4bc41b9930206e48718984855725ac164894482af009c1dd801b21c62fe40ab4295918a230a13fc27f003a009c35486690c8e3dc4169869284ff004c00e82ff004e09fc3ba86490d5109fe28e801d004e09fc148c6a90c86199213fc31304bd09f613e8b6317c20aac5de427d84fa1cac5bc427d85460ac45e6425f804e093e00e86a8849b093465282ab1941093615182b11945083e138895e83ef0ab46ad41ad835a07dc70f82ad1c9507de0d682b3054a38aa0d9c26501d906b668a8cff054e34220d0cda31b8a0a9c6d741899ce63df41fc40a39cfe002a03ec7390dbe1cd47a18eaf1faa40fc7e1401f8146004e009801d80fa002a00cc25f0015004e009801f003a006441c80470b3904de36c8d4e822b0fac42082c680bf219c7e0400b8c22287c08a805f12aa011c50a800b0d42288c34d8331144a228c0d986a5009a04dc50c84350212062427f4115822a2554055824e822b25540238a150d42083a02fc05f12aa011c34d8a1480bf017c4aa8047142a002c0fb405f83ee44445118955008e285402f8a25114628448888a2312aa011c50a80ab035a209408a86a5009a04dc50c87ed086a06820d6c955008e285445181ad036607dc126824f942204564d9811511e109364aa9111008e28540fb820f80be288a0fbc611143d04ee207813b064d06ee0dd81d083eb2a94023898e83cf011c4c641df935a011c49a419f833e383c70a85ed1c2d067e0cf85f70be238620cfc19f1c21074659e85f50bf639ba0ddc5f30bfa39b20dbc29119b905f61558d1a82f303ac072833521cd04560b98f20814f10b455c407d8d4a01f204dc2cd119502166eb8dfd03fe08241058db718be320c723407d8d420bc403e830d022a01f40dd81b71526045403e81bb036e272c02680a702e6021418590d7052e465c5518243037601f40d981b7022a243c0bc81d10ca229dc4258119013645b413b89f715ba00340be88371ed23d8415d8ead06a2445487a417d887605f41978a6b1e622a020e8c1bb00fa06dc08a869b1529021605381150109)) (q (ReplayFast.packedGroup 6 0x5a40b38bd10b32011c18d8be717c6144c1e5813115f202c404b8269162507c603182710012075c0b48bd1003a07c4502804712a107c610f8adf03e22d1a0b4c4ab00c609c424d867d0886097c2b081d282cf05a40b3800082d3018c138825317dd059e031827117a20244031800903ae05a4138823907960de4238816704060e741cc91670c3213ea101c11f00b62fec5f38af915be2fcc58980310132087c8a58af3000d05a6239864d04720f2c08f8169072e09c40e3cbb317a22be45c38bf317d2081c19a416984e22ecc57c8b8715be2fcc04c820912ed059e0318271176500260318271001104c60e38af880c704c400e820302e20674273806302ce11c41ce83790ae606dc0b381688407139c03181670405018e273847502d6018c101c43f0992080c20b406388e20e741cd84e7004e00740b8825100c606741bc847502d606dc0b4c43f16462bd45ee8bd50882011c10c4063803a12b4254844508e211d40ec822902d606f40e0806301d202a2098cc8303a5024604884e70952126c1ef844904a6000420e8425077210fc5768b4d16aa2c5c04c801a81231124254849b07be094c00e841d084a109c2148475087202440b4843c812310fc222847308ea04c40b680910c99112620e8429003a10940df84a909360f7c0b884ab08b910f60e084a909360f7c0b88b46883b12a424d83d8882f20dc48d804711a50fe60d08d9a86e7172446b40df86e6037c1fd43f58c9649c21f8c83714910f4e2e58a348727172c3528a34870b122c2a241e583ca096219ac5f5224d0c96202871482870cd40a14307865a0c1a048c22d01210bf623c82fc8613127c3ea407d80fa0c9216ac02707563674099810121f90af615e8880803f014400f428b83b208ea143c2b505d5093629c83088427297c055896a83ab09b407841a1849a36740b881a104b900ce28f8032834303e46ce81711b4e36ac2e98385042636a41438da505aa068435b8723051506862bc8dab0a2221b42d081d507720efc6d0895903410b566ce82d50ba50a1e31a87330e460a1c16ac31b05aa367a109c5d301f2084a1c2cd9d0ba603e40b88da70bde36a4109c213040e099c6c0421384da32dc13582671b3e360418d880881f3367415882a302e22d4c28a824d005e03e41c28de50ba6084c2f7912b1c5a1c0c37e826d0d961c74663815b1ded0e166ce81710472097207cc24d1b3a05c45a982a3056237bc0178515042644ac38186cb0f5a03e40238ef7198d03e628a821322561c0c365802f003a009c3d680470636000c6a68e25077e03e47144317862e0ac41518bce862f2dec1538b60849b093418b436782e63c840ce4355803a24121a7c2f70d510c666fb85eb1bf5024e1bc8092862f32241538c92861f37041c08c4484ff09fc3494295a19e322a107c027052a017c10783ec82fb24d402f8946816f356c0be8d4a803700c400e8ee308921d3436680b7008e006c55942fb899e0fc2177c3d31d6905c60b8861502e20c1432642dd811a459a165c01d115d0ae6187897d00be24f212bc3130349083e44a84171131079e305804c8377011c4b8413b8bd2105420781e7027506c601389b100be28020b8c67b008b01140ce413b955e103c550411d804e225c461805f808e0bdc4bc805f0d2e011c17b897900be190c333802706320eec400819d009a04ec1808693245e171c4b8840f09ba1e043c1878d0ebe156439f927b128a06c44b9843d09b618c487184910caa194c2cd859f08960474107413b809a011c17b897900be199c0138319077606740dd894505560a0c93d8f4b02761e5c3c8897312e2117c0b882b9070a46020ddc047009a009c18c83bb05ee25e444482cb00be06740d88973090a10f426d90e30f2e125408385fb06ce1daa0d8c02706320eec0268643008e19644b681b10916135c3c28753245248bc2e3897105de0bea02fc02706320eec023819d12f616cc02f82570ca2188c15582dd0376013216ec56f0c9a18e47a2848b12da15c444442cb8596011c4b98355008e06740c488ca85970d5416e8581033a0b2c02f859485bb1a5c2c0819d05ba3cf43c1875b059643740838047009a190c91789711ed61164207896f066e3faa16ec2f70afd095e181841c841f0fd433c83e68247048c01041d1808e235a0d2c6432101067600e81a5033906ee7b185ef092d0696023820e833b09c451a406385ce018c01040bd833a25aa05ac1a509a6034c18b85e1016a02f40dd825304ee178417f84430bb61494140926c837706942f080b5074d02f60d285e103b609fc22e40b584e2069418b80d3017a4a3c128825704ee0d3c0dd84a1096202d41ef82e704c23e4476941bb81a6134c73a80b908ea12040ec926c834b007405380a317121aa20cfc4c1065614bc0bcc2f70cf905560cf81bb0bf20742053c4d3085a034c19983e9091e46b427f852701de0b740aa817900ee023411682e7088a069476180a7097a163c1c984f885bb034c21680ef235a069c1f4852709fe134c1fc84cb1d86024c17384bd00ae0b741d784f985e23a921fcc33307d23b4c13880190492034c21683e906960fe41998271003213fc247826b01710556216815507b603bc25e84f889ff00ec07744f9811a3b0a26dce730c62266a009c6410c8a0aa412f867c8017004c00540a7814e002a04fc09f0015) (ReplayFast.packedGroup 6 0x3772071c2671bb9038600584f481a7002c5f440c78016358a062c00b003100d60058d0d1cce00d472940bf9dbe0d8205cd0590ff502de0178294816738045178e0681631a8c41f40a9853e09240f0802080cf031400280c680c7018c2fd80be80c739642fc8e0080bf381473085f31cc9009e82e8ee51d85003e0ea861c8017007401380a9016206f4031800f00be07f4005819d02e2094403380b7017202cc6a440b981720acc6aa8d570bf232048928d34817335e46be85f9017102de6728cd919ce338463a8cd719ba17e405b40b99a9235f469d8d5b190a35b405bc099063642ec8b2406780c606741698067016e33a41528d4c816f0a9c1598cda80c7003c0548063020220ca031c00f04a2003c02f81db016e089c01f80b1015209c491e80b904de03b403140b980be0b3417640b780be003c0ed8549016e013405c87a70cd241d205cc00f04a209ec2a4805f03b602dc02682f3015209c4058800b0a5213a411a831501ce050c07140b785ee002c01385e9101e113c354400f816202a400740b584ca03ba02fc27100be3b4c05a405f815202c402f8027037a002c69140b5841a05c401380b7015202c40de800b016902de05481b7033902d605a8d3c801f05c40f8800e816b35546ab8c811a6a18346a840b3856634f202fc1b102fa077c02f836711d502c6054800b004e413c3e140a984e2009c05480470162072c055928f118502c603182f70016009c0ab80a9008e009c52f80a9016205c400580b5016613bc15c40b59ef20502059c19d17f205c40238a5d14ae122c88690850f06041c0cd84591d8a11ba058c2f5015325ac07c80a591560022043c0d3001101ae30e804c80cf352c0fb8cdc808b098c73d402d8252048a011c1691da5003e0ce8027016d002e007815f004618542ad8279005a41d4005825c805b008c2ad856f0c1e0b4c1ab4023803a009c1a78695008a003c237401b87da10540c2400f803a09c40138c8304a200b40338ed303d2004401f82db001e11648e8816b02de11ec0a382d9037e0bdc169801b06461aa41218167014a05da00dc02d04e2019c0f482d3001a45ac30783b2801f01ac138806703d20034769817104a2320c00e815f004e192c00d81bd09a6003c30d860f2422156c3ee80ef15c20ddc0cc400f84e2019c76981e9007e1164325800f005a007401382d90ef20bdc16986a9210202d426190c2803709c40338ed303d200fc22c802304a2320c00e8171033a009c0438cdd1a6a32046ab8d511ab6026400d4087810e33a461b8d490882087c0a980471191021e1598c7519ae339c67180990afa0f0405986c90d9a3aec35b8ed080d709c403381e9007e3b4c016817104a200740af819d004e0704035869708b2059c3e08379036e34d46408d571aa2356c45b857d0c6214aa035c027003a0704138806703d200fc769817104a2320c0ce80870bd2186c908806b016230bc61a8eb11865021e00e8027069d019e033801d004e15bc1a7406783b208a4016825104e2320c00e815f034a183c29c868d0d1e15cc16c80e10ef206b414e808705f60fcc1f780a90042052441980670172067401381bd01da22dc43f85af115e062408e4087804e10dc0438276835b1de426882af053e005c081908881c313440e38103035a038413b41ad835a021c013820f037e35046b58d53063622ba0e3c2710ef2120c1fb9039035b03bc03141a582ce00b600e8271005a00fc0f482f702be009c325856f0d520b343138340834303b400441698ae63b0a07cc047034100b60b8825104e2320c0ce80f9035a1d0c04c857d22ca1c4c38b87190e1e3aec35f86cb0d6e00b40b48c2b1a16009476880b31a0a0ee41df84571a0d05a60ce8171035a09443a1857d01f202641388c83034a071c1538c29043e00940b441c7902e009405983b9077e0f0440c84571a2100b60ce82510e8603e404c8171035a09c464187b9005a071c0d282b3054a316c713821f02a63b4c03682290096373a0e3c19d01f200b40b881ad04a21d0c2be8099038e38ec05983b9077e115c40c41c7805a0264138819d055a37b470e8ed303fa05a605780470e2103e60b48810816f06f405b81c701f2349a0d0c05f126d057e00e8565033a148413884f7040639c42e9851d09e6192c2b58569034207b40af827d0ba607fc5208bfb159e49c20f6c19d0ba6068413e827116ca36cc9368a4102be07b488984470616168c02683770bde17ec6da82fb1441068613e81c7062e0684155926d0546011c2768d8a840714840ce886d0a3a07c616b825c80370f0400d41d3872601320e3c2b1054e0fe20d2c1a505660a946f741a599f60a9c67c416982d2328c1528ca482d30acc1568ca082cf0b4c0d2415d800a22a2098c22722cd046602689190812245a06dc31304e2131c14c80db02ba078c1c640db803a0c4c13881190cce117434c81be8163306c60a82b3183d01ae15e887f0c02011c03588848123036c15b40639122017c45740098b4e0b2a000c00908e600041ca864c8003024400480630aaa000421f905d08860bfc1e88ed304e211c41cf811f0a7e071a031c063001102462398f0280c70a4c0e9400980c609c45d9806304e22f440048221043e081c5f58b8717f62b7a004c1f102d2059c03181d7003a0244239800913fe167c7f18a0280130de403182710012)))) (q (q (ReplayFast.packedGroup 6 0x17b40ef444f82e217bc0f4421f843e00da225c38104150bae30a82ea83e317bc2f5819a83ab07540f883810395112621882da888307c41de81c6804f17140134231990608c40b5443d88de392402744379e8e3fd21b5c36b05b5109e7f282da884b078c12e44198806104c179441784da013a0adc1c30a361bf405b871d02b5102e1d5804712790fe632186650a3a19321ddc8cf008e0da200ec999008e0eea00dc01d00350f4e00e83d28233007408c4185803a061209dc01d027502f600e80bc83eb00740fa438b803a0e2a07fc01d01fd052e00e814a87ef00743e143f5803a2c0a1f9c01d111d06f600e81bc87df007453243ed803a2aa21f4c01d15410f9600e89d287bf007443143cb803a21821e0c01d15550efe00e8a468777007455843b3803a24621d5c01d13a90ea600e8a5a874f0074556438d803a2ad21bbc01d12350da600e891686cf007448e4353803a28d21a7c01d13810d0e00e89d6868300744ee4335803a26da194c01d11b90c8e00e8a5e851f0a3c11981b8850f0a64143431b897a3afc01643178baa156c30e430b887e000476142e5a45209c42ed82e48117022c16d40e181c20c261d082da811f023c16d42fb9dca0b6a0c8c1730dea064422f846b2166136217bcf1f02263edc3cf42f5810640ea179d07f05b50bb600e840d080a2a9a175c61901c1084e00e821285d3031402782e58a4a16ea171c59f001d0b6e2e7801d14ad0b662b781d7046d0b5e00e8a628557007415542d3841a097418286150c99069e0d3800885a300744b542cd84ce097208ac64302290b2e00e8a58857b052476c4121828a04840b540b3803a0eea005c00b0165018e00580628573002c184428780160a1a0c6c00b03190ac6005845c8027002c0094137801604da04fc00b013d02560058094821b002c08642af8016131a156c00b1a3904b6005812c854f002c168401580160052112c00b044908560058214854b002c7e542a38016102a14ec00b08a50a5600583288527002c2ef41e580160792146c00b24650a2e0059274850b002c172427d80160eaa13bc00b074d09c6005838c84df002c6ae426380160da212cc00b06a509460058c94849b002c65542438016376a11dc00b1b7508e60058e5e846b002c72b42198016329a107c00b1c5d082e0058dfe8407002c6af4201801639420ffc00b1c9d07de0058cca83e3002c72a41ed80162fca0f4c00b1cb9077e0058e0683ab002c63441cb8016398a0e3c00b195d07160058e368383002c6b341bf8016337a0dbc00b176506c60058b44835b002c5e841a580160ba20cec00b18c9066e0058e028333002c7194189801638e20bec00b1b2105c60058e0082d3002c6ec4167801632a20afc00b1b71055e0058cbe82ab002c6e84153801634fa0a3c00b1861050e0058e308283002c64c412f80163142094c00b1999048e0058c70823b002c175410180160b8a07cc00b1bd103de0058d3681db002c6f540e380163092060c00b199102d60058df0814f002c62e407180163312035c15500d501b60058e5880bf002c6b0404f8016096201bc00b1a9d00d60058b468057443c7b58e3c804b002c100400f803a180c005823b001638140128ddd023a002c0158ccf009e38140078e65228e1c3436086d300e217d472d80f90016319c0158ccf195a03b404b8865003a18dc06081510aad0096012800b001e017c03840258452002c5f78bf107e9003e005800f014e3772007c00b001e359200cc10301fa0b0a007c00b006a32b40758c67004a3814104802b199e025c00c823b006e013c00780e3000e01b41bc81510a06075c1458e3502a6343405a82850e36071407b812e816b002c05a40e38d7a1b04363872102b6185a01ac00b006e00ac0078bef17e203bc11d80190076320c20c85210b260a841bc808b00f20e3c1ca824d05e2187c241803504920b9c8664071801e013201bc00b1aca002c730807118ce38140158ccf03923b5438d820b01d600dc72d40b5863609ac7264071801638140158ccf03921c3436986c10416013c0328cad01de08ec04b92530422219406083791ca605440c78ec508560402015c00b0246002c00c8e5b1c0a003c13684991cc9003e01580e3016a003a015c00b00e2394c0718c670c3639843098e051cca00ac667812381d23592038c0e3001e01c405ac00b016a0062038c00b00e210c4762823a81c7002c07180f981d63592071c0e317fe003a071c00b001e029e1338018801f002c0388ddd01c6319c0078e531c7a3984702820b0a6617a451380a6801f002c6ee80f9001639840718c671c0a048c66780e501ce003c00c41238a1a17a41a140f98016186c6ee8e05195a002c72d85e9077a00c43078e6501f204761038e3481f33b5c1448005227e1c7a071c00b01c6082470240e38bd2002c02591eb1c09029e66780e51ac901c600583a900161a8c05380e31c0a01c408040e38016029c35183e901f2038c730910f097a3ea408040e38016381400c842d0bd2152c30e826d199e39a407140f98016381400c842d18ce42b48f6800b01f217a430782651cca37741f291d281f3002c10480f880e3002c0a8842d1cb60ee42f48451195a07f40448c67023a39841c180710d7a1b0436387210006011c146411d801607f42f482291bba012c8f54101801600742a040f984ca) (q (ReplayFast.packedGroup 6 0x340f241338bce0cec1db40ab8156011c5888341058a0eaa089c20d04b20e24151817709fa140406b85e706ad0446023835280d301a40d5401583ba011c00a88ec81ef121408d8493089a0c1c19b864d08fa047a034c15103ba02ac0de805103ba054405581bd002a01a408981bf094a04ca034c0f705ae077400a80ab091a011c1a19085022201a207bc1dd02a202ac0de820d01ee00540a981b103fa3cf43c18f390f02131402381ad068605cc2a98675225d06b679e87831e3e1234055804723f62f4c252833480d307740a880ab037a011c0d6833507e2044c03441ad82a2077405581bd03ae0b1c15f8039087206cc11740698aa601a405d845e814f089405a80a7035a192c104927102a9081e124846883bb011c191416183d60b6a0a7c3d106b9051e29c81348193023400440a981ae03c2019c2b9088e0b6a015c033005501460dc801f82a6087c00f80c502a608840a3801f009e320c1fa803b0a3a058421f81fd0152081c22a85390b0e03c409a82f100a20bd404584830192077408040c982060084064814e840f10fc0b0804d055a0af41038d2f0bea34b215ed1d71ab10ab60a3801f087e039c13d40a981522cca0eec45504ea03c20b0c221003e1854062401f8892007c21f82ac803f10fc00f8b33167602a61038b40803f08840fe803b190614841fa81dd057a4a6c00f813509fa14ec865844702c202a4161401f844200ec64183f503ba0af494d801f0c3603c215ec22103fa3b6c04941dd8442320c1fa803b0a420af4078801f08c203f40ee44618442320c01d82bd01e2007c2308103058511861108c8307ea14840eec22103fa0d340ee4459888e024a224c44902a50e561ca804c844308840a9443f82a610fc224c21f028d10fe5fd8221818e088401b44338c320132218c36b06aa0dc2217c5cd20a90fb619f83ec885b0ccc29a442b87060dfc16d4261810601e41304429875a03d21adc1bd00bd00f601e835a88470aa42e242b381960344148420f8566083a210c39f0611107e1cf804c883707840eb8244881f06d41cc86f887f302240b743ed83d60e0a1f5c36b07fd0fa615484e487bf03bc004808703790f2e1cb83bf81ae03ba1d4c36b05b50e86183864c81eb0dac1fd400981ea0022079c0f300110db61b6800886ab0d540044083810600221cfc44900110236046800880f301e4004408b811600221cdc42d00110e662158008872f106c0044395884600221c8c421001103a60748008871f10cc00440e781ce0022075c0eb00110206040800881af035c00441af835e002203bc07700110346068800881930324004407580ea002203fc07f0011032e065800881cb039400440018952000211ec47704790b5615082d486f31214810435986f20d621afc37906bd0d6e1bc835a85b70e7c16d438387320b6a1b8c39b05b50dbe1c882da86970d2c16d436d88520b6a1aac41f05b5020e04182da869b15b416d408d811a0b6a1a4c34d05b50cfe2b082da85eb0e3c16d42e58ad20b6a16ec39505b50af61cb82da80f301e416d42b986de0b6a0f5c36d05b507462d682ca835716041aa41918766011c468418d87da011c4c9418b83a20d9a096c59507dd045e1b8922c8213083408e402d852e0ae200ac047005a042416b838302e619dc0268009022e171c2eb85d5021604b409f8407067e1ddc26e80bb05b61e04218875f08c2043c7bf864f041a0c041b181a5002a129c17a818305ba15b40d5412d805a06340264117805a04241c1867702e60b5c0238117070600b4096810b009a063409f8407244205cc1d2840720ae02ec1a4413f808e0b2a096c009005a04241c1867702e60b5c02380d7021e0c041a441178602043e8ad83ee8217011c1d4410981ba00b601691110146004c25f402d870600b42f48458805b199c18986950c86043c16b922f0b8e0e84016813f02123d9c7b581eb05b504260b984d5008e04ec1e583df07d213740c887831e3e3f640c5811702161faa016d22f0626199c26885e9008e0efc2078191001202ec01682e504ed00b621f84bd02123dac096802d057a129a1d0c3130d2a17a41f587cb07f2078c237438389aa084a183c57305b50aa616d842f0011084e023821303e90226044800880c7018c00740138706010c00990491da5004e82e80430a4e311c7b483831d8a0aec15481790026158418342a99d8a0e0c29382a88707149c0218c4707050c6672183190bde17e472240ef81de00221c1c0130c990dfe1c1837f08dd0e0e71e832d07050dfe71e852706fe0e0e19d831486ff00f42938c471c7a05e432f8314817f010c15a80be83db0e8416d837f070607b462a438386fa0e0c629437f87420b6c7078c5706fe3832154c5610551117e03281a085af25e402382d6836b06d4004445d848e013a22cc4d5049d06ee0dd83a8873b323c63581c9190d0a1e12d8279050d08de11b821503710d3e29e853907fd07d649b8047069d000623880011059077e0ef800e83db382c1c08e0e836f3c24127411f873a0b6a069c1b701a6047c2fa81ec827704ec0fa8409074f0e9c023899488af011c1aa444b8d16093a0f8c5f9001d077e0f881df0bf2072a101c147018e0e04101419b825e112c0cd42a38cc20a8a078c0f10011114e30c824e88a343ac00441b383660022102c533040a3bf2227c44f0bf6) (ReplayFast.packedGroup 6 0x18e28b834709f100ce01583f50086149c185835f00f202fc13b402b83ae0fd402185270616127c32784b30cce09e4015834b03d6024c1b6853504a602dc17d840f03720bf419f848305b600cc09c806501ca481c7518021052e040418080db01be01cc03180ff859e06aa031c9f90316018c244831c81bf06e4026828300e5036e02680ff01b60a0c167831d109e122403140b78cc2199c049824e8057024c293804306be00ac33086671ed6037c127402b8a4e010c1af86610cce024c01582bb1e0a093a015c093041a00aa049c39b085900ae01583d1018900ae259852704f219ac0eb83f50056149c021835f037208841fa80e5240e024c1ba805309f1024e049802105220412006c00d016d03fe0068372817b003405e40fb801a0aaa04dc00d0135036e00680fe8163003423140af801a3bda056c00d015d000e0068002812300344b94073801a0b42031c00d133d011e005806d0be607a201ec26d01dd005618b804d002a14e40314015862e00f4026400d802a17440064015815a00540e8403d889e003a00ac00d019a003400a8091007a011c1e280f6807b036c01e4047802a003403982a9015a03ec1c5804705ae3c145b482b306fe03ba023c091081217a402383a5001a005425b80ad0cda167c7828b69066e0f0c3ac8eaf21a20c0415782bb0529011e006803d036a115a00ac00d0d3e0b5c34c80ad012203ec0238015009a02c41a0888707c902c607d800d007a06d404880ad0d3201cc154869f05ae02c400a8109009a011c0b9810b031a0e3417b86f1233e02ec077410b8ca20b2c476843b065d042602683e3008e0ca41b48377031604640b983a5087619440ac40b184ee00f400680ad045601cc03c808301ca0aa41f6809d841a0e1c143804f02620f82039c01500e601342a78047012202b417682770b320f8c006803d036a1a6434f82d7013a0f5c3a987b50bfe17341f7409d808e02741b440ad812202b41b2800d0d46013420684b9073208342528387087206e42a7810901620d7a084c20d018a166421c829d12520f640c3811507460ec40849017052e171c01081f901a209ea058c00d2342065c056803d036a042c14e80b08217003478280df87320acc07740b185e2035416f8207012502b6056800d09720e640588349053a0b8419f816081630dc41ec830903d60ebc17282e0815b0034351804d073202b41ed82dd00c502b619582d7068e0cc42cc803d00f2020c072800d01f6133413880b1056a0a1c90381eb0042111414b811d0202193c18086730f9e0bc475784830272422c0fa4091801a00f40da80df037602b406b839101de12dc3e986a30d3e3c1414a8b69024a078c71e80910bba0c52056c0d7072212dc214908701de02b4103810a821b035c106810d056e17742f182e0821b471421240df837600341c880d700e603bc06b800d0d460e4406f8083085201e41f5836b0bba178c1fd84af076a0084086838320ba0d84237410d821a1a7c950410d821a0a6c83a40df807a07f400680d7072206d40878093002e037c15b84af096216442f18115870e042414c825a821f0784138410b8972421c1d68fef012501ce25281b8807b003407b800d007a0e6409f800d007a0e44085800d007a0e3c02682a9072201cc08786990672121c2cf8403074a49641b28769064a1d440c581070a9e0fe40dc410f809a003402383c10d3249641c64073801a00f41cc838f00e6014204ec04d001a011c1d992590d320d9a039c00d096e19b402681d708ba13ac171403d801200f40468050807b002403280f1017602a4087800d0b8a03ec01e8113001a1714023807314ea0f04202805e80e7011c04e811500e6409a08ac04706d20c7c0c8409d875602741f2403d807a0022087c6f9001903ee00681af010e3cca07bc69f05ad01a618882ae802b1a8c006c069001a0b5c00a8047023d01a603480fb011601a40238323042605cc07b8115002a003416b810f060212147c4816b0272052481282c70176106a08fc35302ea0c8a07bc015020e0de419b80fb00d2022c07b834d0841044e044805081f7011c00a800d05ae121c5e9835301f603de07b800d01b6093a07dc015090e003416b8bd3072601a407b811301ca01fc03a816301f60fd408b820d22f60314305827a82270054243800d05ae2f4c1c981dd00d20484088811300420524068816b020e40640e8839b01dd044634b80cb049203bc22980c481f701a404482d881ef01a400f80fb01ee044404481b882370924123802104b60a6c1614117888a12a425692150041044e09381e1058d044606581a081f7052403a816c81ef4a6c010812700fe05ba006c695001a028c0e8400d801a01a40f9801503ba1a74026841501ee04e40a481450cc2084c142817306021daa07bc01503ba39cc3c1800d0d3a01343ad83f505f203dc2cc833b065a097c18a833f0a96432c80c83c703262f9207bc00d03ba005473987811e861a740268415042605cc17c820d0cc21d7c7578047054a02ac1a8830121160654884846d01760fbc343842f0b8e06ec2cb81170802096c1b581e301f502ae24e84af02f1003600a8047001a046c1a9400d82fe044434e804d00d2005473983790f021e0c19b85590146074420a8493011603dc0898301086202ac05d800d067e07ac08f400d88620834099827b03f6))) (q (q (ReplayFast.packedGroup 6 0xe6c1b68403077201340cd819d049a04a4100837b0006025c02486c90d8a1ac438786cf007e03140768599047e030c1208585202d00fe024804d04a6077c13381ef048500e6008801701d203ac013839b009a0db4147804f04ce00e40cd8215049a04a411d8053040100e60cd85f303a9009e05182d7004e171c2a58011073601341cc839706da100c10680c50b3217fc3dd8f5f22160e9c1b2845a806f005c0cf4027804e09da015c0fb014d009e33680110732095c229402580a206f406481b8802300440138333009a002c106804f004e094c00a818700ae10744948331053a0bc41958333034a047413a831301de00ec12784cd0972201c11e84470906040c010401981160dc2008c0390022006401283df0102006401c8011004a0f7c03b8027009e158c1a38249066614741958021005603c40de8f751cf500ae20b82690056093a012c089008e08ba00cc011009e0924013851d068e0bc419981b9004a00dc00c808b00ea04d4010853d0a7e2d642228254806f00940dc8011009e092401c8027066614741ef8051010e0b9c01f803700aa0114010403f810e09ac0a38260806f00e40dc8051010e009c199832b006d00960dc80110072009c199851d065600941ef80510106021c09a81470a7e00de341824e804b01fc00cc04700490046013851d00720ccc01b80590032004401f803b03c20f7c02e813520c20dc202ec3d301f606e427e829f04c6029a00cc02704a600e401b818700ae016400c40578196481a00cc51d068e0bc41298037083a24a40f283f500ae006202cc0270a3a0d1c17880390656076411683070ac60b0407783cb07be110c06880cb00421fe40a283f3090500e60138333068e147426684b9081e00e400a825307b224a425483b1075a0bc434c805709ca3ee402c80ef00ba07641838563058200843fc846520e9017600a8b690a3a0d1c1788253099a0cac00c81e100b60f4c0dc82d701360214318809080330794010855f05fe00648654059845a0394938827a8073009c1a3851d009e092402c82f1081e010c16a803907a6017406a82de80bb0a4c0214059808e009411781b8804f009c1ed4057888e0162029c09702b5011e027826501dd010600a827080570a0413f402385b20e4a00bc01508de008c1cf836d002e148c19d836f0629008e00a82a708de18642378023008200aa021c27d058e0f4a015c46f0a4610f47c38358804f005423740238a46053a00ec267051d005e2378523087900562938043006e005400b839906b9005e00a82a9006d002e023800b0bfa17d40e54015806e009c00a80e50a4e010c00e8ed3011a0d7400b8ea30d46013401580bd037610340a14017803a3b4c00a822d1ef1005601b801d1da6010c266802b0616005482483070046192c2b190fd00a6005c07e848307961fe200ac527008600541d483cb06b9005600a80cb01dd005601b802709c206bc29380430056015c16d835d06be03bc02e82f10c820d1c00a405d9d4e48dc7824057806e1a8c026802709c2149c02184cd00260c2c23e805701de09d4783806b22d206ec15a8589059207ac206804680af00dc00e8ed30a4e010c18580ef08fa1334783813d012900de015803707be00ac00e80bd07a6010c02b81bd026e0a2c7858d4a80af010c015801d00263b4c18584d300ae093c33386430c9a412418383cf07921c9c02940578056007405e801305ae0f4c76981fd0bd2186c3098199016a06240e2862f0a6e3baa029c0430a4e0d747b5835e806f00740158ed3008608b4029912907a2031405e8057037a00da02bc39b01d6039c02681a304d60c62029c01d0056014c05e814280a7007401580bd0a4e00747698227045a004c0fe8043011a0d740db83b906660314035800f02aa02d4233826d018100ae015805307a209da029c01d1da6014c0478307074211f416d4053803a3b4c01580530a4e010c1af84bd1ed60c6c03d805700ba140400a405d8a4e0c2c17880599e0e03ba029c05300560074293804300263b4c1858333068e0f541e6805906be3dac17881b719060fcc12780ef1e0e199c05084b480b30bc41d0405789460f72029c40f0055005600a83dd075e096a015c01d1da6010c8248053003a3b4c293804306ba023c326802b08fa138c16d4053803a3b4c293804306ba004c18381b7003a3b4c293804306ba0c1c047864d08fa0e7c16d402b811e0c1c82d864c8027028c009401d8056417400e8fa90256149c021835d011605ac0908fdb02920cfc010811b01961eaa00ec043003a075c0dc803300a1007601581d70372149c021835d20ba1a6478281070d46013421181af00a6007416583bb031a06141418058803b149c021802b20ba0d740eb81b90d4601340298423035e3c14083869900e60a0c319840900ae0644205801d00b30c0c03e40578056417425b852700860d741548f05024a0432029c0ff00e501460de801e80670c441fb808702960534122402b80a600ac0eb83f50086149c185803306da0f3c1e4839900a20d7c25a8181056a015c0de845080af05247454033806603ba029c1d70372014c074801e80a700ac1fa80430a4e0c2c04984a103060ad428b805900ba0d1c178848280a303ac028403383ae06e401980eb003d00ce01983f50086149c04982b500a6015c031409387ea0c2c0158edf04ed) (ReplayFast.packedGroup 6 0x601180730002000c028800b04de0fa420180f10012032c068826901060234010802d03c9002e011809b004601cc0018051001602340dc80690cda0a341e980e500f2020c023809c8017008c001805100aa19b40058015086206ea005c0630a3a08da001c00d00e60104007866d000605c400580690a3a014c031858d037208a40184003801e19b403a85870a3a01b4001805c801f003c00b80290002137c00b8f61012100a601180730cda011c19c820d005211a40dc8069006e383428e8076805300ac1e9400f855200060398023000219b4030800f008e00a4034802f0a3a014c04980750b1a117402080330c9600ec02d803100ae1102018c1e901f207fc0b38169013200c418686c5015900a6011802900020184007866d02e201440438045014500a6011800100c2003c336851d00a601d42c58171011e021a000c073000219b4137831300650006011802f00c2003c336802900b2163403a804701d2013c01980010c8600ee268827b045249b2017c66d00f500a60118061001e19b428e807a804f0214011401d80a2017a006c027001d001e06b8400800b01a40394003800e143c01d8217000a00340358003038e059c00b821903861bec76a81c904ce0942006c0970019001601d806b003a00a407380eb1966007401480e70076001c10b850f024600bc006800504ce08140ab4029803a005c01d8007042e01ac01e803f005201241c0824b0df63b54133877f1981012600e803d01c500a601d806b000e085c00e8017007a00fc28782670052304c611802f001a001410240298a1e092c01487030d820284037804b18d900fe2a58c2719a2334c639815d016100f601d8007042e094c2a5804c803b00742a5803d00150076001803f03ed001e2c68007012a00ec0358253000600746e18c8d1b7e099c6c3804900e232ea024c003003a001c01fc0e500bd0076003803b00d6094c0758d25000e03ac2c6809504a63484133800701d600ec129801d1a2e01c463e401d84a6001c07580e71961001e01d806b04a6001c01f8017003a0c3a01fc03b00d6094c001803e800f00ec03582530006001c01fc03d1b85001e01d806b04a6152c00b803f0092099c61d80071842310460b8c3900e300c40e680ae800f152c41e800718d632d41088cb8800f001c35d86bd1daa1b1c057839c809301ac6e08c45197a32440188223000e4634057403f84a603a414782731a4900ee129817d0076000c64e803f183203ac63f403f8076000c64e801719360e0410e88a9009231bc0748c7e8077152c01d803f008207b201fc03b0a1e094c2a58017007d013607481b9036608ca01fc215025e066c105815d001900ee287803b012e003410d80b48077000c03880e702e1000e0268003007e163401d8095041500ee01f8253009a00ec201803d193e365c62c80b1000a159a00ec54b003900fe01f800e80070134286837d02820ef401883451d7a000a051c36b0705025604a852300b102868a4800c808b148c022807505e5009e0308022803f009c00f409b85c6007a03dc07b003d01de03b801e8017002c00f4011802210aa04ac01106fd024e069801e811f106400f4063803e0044031405d8022017400f40018022000400f4087803e004409d401b803e004400d4085a506007a040c1a9003d01fe911801e80a70044029801e80fb135c00f4047803e00440234045808a007a03ac01f002244f2035c5f3003d01a6141801e80cb173400f40618b3e007a02cc0111dea007a02bc5f5003d0156204801e80a3104c00f404d8bfa007a01fc5f7003d00ee2f8801e8073105400f40378a9e007a019c037003d00ae3188234803f007c01f40238022074200fc01103a2008c0158395006603cc00f805f03721044046403381ae00ae0dd8033005602ec0118f32806700ac05d802301e2107c0d08065091613543fd87850ea6472419e84070f1214341b283a50f021d7c1f3852d007201440dc85510f361e743998ed50dfa1c8c89c8c8b051234641138d288057101c011802b006500e60118039017600ac20f808b001100e60118113034100ce20f805e804b022c012402b81720362011c02b054200ec01f84d501ba008c01c81e1006601d47c4802101a200ec10680c5086603ba019c033037900e601d802b0542008c0dc820d04ba00e410a403f819a02ca015c02b007e03340de403f80d20ac4312804c805700ec106802b00ae005402a402b8076074c02b803f037208c423d802a80ab01ac02c80c4809b021c03483110d8500ee07280eb04ee079c106804f04f6089c0208055009e09ec5c2803b22c604c4030811707ea0fb42788458804f17a401340238046013203dc5e9036d01de2f4813480eb0444026406b88420132031c5e9087901762f482e8800317a4000405985d6013202bc2d300990156182804c80a717a495040478bd213ea022c5e922d100fe2b7804c8073185402640378bd2093a01ac26f00e5009e86581348023004401b803f0072009c008839b009a00d406381530be6070201ac04509a200e40138011073601341cc836d006a031c0a9844b0bf2003c1e882ef040601dc04082b4808b00441cd8399049d00fe0dc8039004e088201cc03900220db41cd804d007e153c0dc81db004e03ac00b8045068e0c52022c19b03e2013201fc0390022005c07480eb004e)) (q (ReplayFast.packedGroup 4 0x21a008c1ab000f001c05281f4800f003400380b3004e1e040128011003604b2008c12d00ca06ea003c00d0002000c00b9111016602440008003002e0d5400980150022041c00381b9086a083c1e940078002000c1aa807d0f0a1d4c002803700fe020401085990b8e0d8c0558006804b1a540004023886e01ca000c00105ad00861c28022803f05ec039401d8af601ca00dc49700e500662d98072802b33ac0114013a032008a008c3390045003e1678072801700e40114009864201ca001c02301520044005805101ae00241f180030042004c0dc40038002008c005805101ae0b5c00a81b90006003c28e8521059a288200ac02301520044005805101ae00241f1801383fa069c0a1823903ee019c36886ff017a0a840eb815f0a32073a008c00903e9002e000800b01ae03d4254836b05ae03bc041862b084e192c008400b80020b5c34f80090036035c1ad808b01dd000e1fe83ff0006133c055847f0a3a007a004c18f0012003406b80f101de06f40b2804280130004004801305ad0026011818f002a007400082d70016002200ac00105ae1a7c0c781bd002a0dac00c4015831e06f400a8021037202240704021804601cc0288069006e383a00ac18f037a14841df80e50112003e1a78076801b000407b400b819e0092001c4711515) (ReplayFast.packedGroup 2 0x3405980010022002c013878d0e7e000c00f8327003a0022001c007000200140dc8003001e0c9c0de400f800e000425d805f006a005c888809e8017009409640058002009405980050032002c193838a80170004193801c800b00440058005001e008a001c4030006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26413 : (runProg 6 (evenMask 217) (s26413,get4 s26413 0) p26413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h46 h64 h70 h78 h81 h87 h88 h91 h92 h93 h108 h122 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,Z5377,Z991,Z991⟩,⟨Z2048,Z6620,Z2048,Z2048⟩,⟨(R Z2862 u64 64),(R (R Z7654 u30 30) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z179,(R Z4741 u8 8),Z179,Z179⟩,⟨(R u87 Z1200 87),(R (R Z5688 u27 27) u91 91),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2240 107),(R (R (R Z6922 u16 16) u70 70) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4989,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z6102,Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R Z7246 u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5152 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1853,Z6358,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z7400,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4268 u27 27) u91 91),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1007,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1007,Z1007⟩,⟨Z2084,Z6733,Z2084,Z2084⟩,⟨(R u49 Z2898 49),(R (R Z7695 u92 92) u122 122),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4797 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,Z5761,Z1307,Z1307⟩,⟨(R u109 Z2317 109),(R (R Z6982 u70 70) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z488,Z5029,Z488,Z488⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6190,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7300 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3550⟩,⟨⟨Z774,(R Z5183 u78 78),Z774,Z774⟩,⟨(R Z1889 u108 108),Z6426,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R Z2757 u22 22),Z7437,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4489 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5594 u27 27) u91 91),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6786,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7757 u92 92) u122 122),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4859 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5859,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2363 109),Z7088,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R u43 Z525 43),(R Z5071 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1748,(R (R Z6254 u16 16) u92 92),Z1748,Z1748⟩,⟨(R u113 Z2613 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩,⟨⟨(R Z829 u78 78),(R (R Z5248 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1962,(R Z6500 u30 30),Z1962,Z1962⟩,⟨Z2784,Z7471,Z2784,Z2784⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4557,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5668 u27 27) u91 91),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u43 Z2216 43),(R Z6849 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7787 u30 30),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z4930,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1510 93),(R Z5996 u30 30),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u128 Z2477 128),(R Z7180 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3437⟩,⟨⟨Z593,(R Z5119 u78 78),Z593,Z593⟩,⟨Z1782,Z6308,Z1782,Z1782⟩,⟨(R u124 Z2662 124),(R (R Z7364 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3682⟩,⟨⟨Z926,Z5285,Z926,Z926⟩,⟨(R Z1995 u70 70),(R (R Z6562 u92 92) u122 122),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u87 Z2831 87),(R (R Z7569 u30 30) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4156 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,Z5391,Z995,Z995⟩,⟨Z2052,Z6674,Z2052,Z2052⟩,⟨Z2867,(R (R (R Z7658 u30 30) u88 88) u122 122),Z2867,Z2867⟩⟩,⟨⟨Z184,(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),Z184,Z184⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5693 u27 27) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2246 43),(R Z6935 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3238 128)⟩,⟨⟨Z460,(R (R Z4994 u27 27) u91 91),Z460,Z460⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),Z6118,(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R u49 Z2523 49),(R Z7253 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5163 u78 78),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1862,(R Z6368 u30 30),Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4348 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z5482 u22 22),Z1019,Z1019⟩,⟨Z2088,Z6753,Z2088,Z2088⟩,⟨Z2952,(R Z7721 u122 122),Z2952,Z2952⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4811 u8 8) u22 22),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1315,Z5767,Z1315,Z1315⟩,⟨(R u109 Z2322 109),(R (R Z7003 u30 30) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3314 128)⟩,⟨⟨Z500,Z5046,Z500,Z500⟩,⟨(R u128 Z1667 128),Z6214,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R Z2574 u122 122),(R (R Z7308 u16 16) u88 88),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3557⟩,⟨⟨Z809,(R Z5192 u78 78),Z809,Z809⟩,⟨(R u45 Z1905 45),(R Z6442 u122 122),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2769,Z7441,Z2769,Z2769⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4495 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5611,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2175,(R Z6796 u92 92),Z2175,Z2175⟩,⟨(R u107 Z3042 107),(R Z7763 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z328,(R Z4905 u78 78),Z328,Z328⟩,⟨Z1424,Z5962,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7128 u30 30) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3375⟩,⟨⟨(R u107 Z547 107),(R Z5080 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R (R Z6260 u16 16) u30 30),Z1756,Z1756⟩,⟨Z2626,(R (R (R Z7341 u16 16) u88 88) u122 122),Z2626,Z2626⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5252 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1970,Z6518,Z1970,Z1970⟩,⟨Z2789,(R Z7506 u88 88),Z2789,Z2789⟩,Z3866⟩⟩,⟨⟨⟨Z150,Z4592,Z150,Z150⟩,⟨(R u87 Z1188 87),(R (R Z5674 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2222 43),(R Z6853 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7833,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z388,(R (R Z4940 u27 27) u91 91),Z388,Z388⟩,⟨(R u93 Z1516 93),Z6018,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2491 49),(R (R Z7186 u16 16) u122 122),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5126 u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u43 Z1802 43),(R Z6316 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u124 Z2668 124),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3707⟩,⟨⟨(R Z933 u81 81),Z5305,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2018,(R Z6578 u30 30),Z2018,Z2018⟩,⟨Z2840,(R Z7599 u30 30),Z2840,Z2840⟩,(R (R (R Z4004 u8 8) u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R (R Z5431 u22 22) u27 27) u91 91),Z999,Z999⟩,⟨Z2060,(R Z6702 u122 122),Z2060,Z2060⟩,⟨Z2872,(R Z7674 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z190,(R (R (R Z4772 u8 8) u27 27) u91 91),Z190,Z190⟩,⟨(R (R Z1276 u27 27) u29 29),(R (R Z5698 u27 27) u91 91),(R (R Z1276 u27 27) u29 29),(R (R Z1276 u27 27) u29 29)⟩,⟨(R u45 Z2309 45),(R Z6943 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3255⟩,⟨⟨Z471,(R (R Z4998 u27 27) u91 91),Z471,Z471⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6132 u92 92),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2527 49),(R Z7276 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3519⟩,⟨⟨(R Z746 u16 16),(R Z5170 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1875,Z6386,Z1875,Z1875⟩,⟨(R u113 Z2719 113),(R (R Z7425 u30 30) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4423 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5498 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2094,(R (R Z6770 u16 16) u30 30),Z2094,Z2094⟩,⟨Z2965,(R (R Z7735 u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4840 u8 8) u27 27) u91 91),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1322,Z5773,Z1322,Z1322⟩,⟨(R u109 Z2326 109),(R Z7053 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3322⟩,⟨⟨(R Z507 u78 78),Z5052,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3609⟩,⟨⟨Z813,Z5203,Z813,Z813⟩,⟨(R u109 Z1925 109),(R (R Z6456 u88 88) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,(R Z7448 u92 92),Z2776,Z2776⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4500 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,Z5642,Z1126,Z1126⟩,⟨(R Z2180 u46 46),(R (R Z6820 u30 30) u88 88),(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u45 Z3108 45),(R Z7777 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4914 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5974,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7155,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3385⟩,⟨⟨Z565,(R Z5086 u78 78),Z565,Z565⟩,⟨Z1771,(R Z6278 u16 16),Z1771,Z1771⟩,⟨(R Z2650 u60 60),(R (R Z7355 u16 16) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3653⟩,⟨⟨(R Z906 u22 22),(R (R Z5257 u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1981,(R (R Z6534 u30 30) u92 92),Z1981,Z1981⟩,⟨Z2816,(R (R Z7522 u30 30) u92 92),Z2816,Z2816⟩,Z3874⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4680,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1192 87),(R (R Z5679 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2232 107),(R (R Z6892 u30 30) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z4954 u22 22) u27 27) u91 91),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u93 Z1547 93),(R Z6050 u70 70),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2505 49),(R Z7200 u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨Z618,(R (R (R Z5131 u27 27) u78 78) u91 91),Z618,Z618⟩,⟨(R u107 Z1827 107),Z6330,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2673,(R Z7379 u16 16),Z2673,Z2673⟩,Z3713⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5355 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2028,(R Z6588 u30 30),Z2028,Z2028⟩,⟨Z2846,(R (R (R Z7643 u30 30) u88 88) u92 92),Z2846,Z2846⟩,(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4188 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1003,Z1003⟩,⟨Z2077,(R (R Z6719 u70 70) u88 88),Z2077,Z2077⟩,⟨(R u128 Z2880 128),(R Z7682 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4780 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),(R (R Z5704 u27 27) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z477,Z5014,Z477,Z477⟩,⟨Z1625,Z6174,Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3525⟩,⟨⟨Z755,(R Z5177 u78 78),Z755,Z755⟩,⟨(R Z1884 u108 108),Z6406,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2734,(R (R Z7432 u88 88) u122 122),Z2734,Z2734⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4476 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z5590 u27 27) u91 91),Z1042,Z1042⟩,⟨Z2101,Z6779,Z2101,Z2101⟩,⟨Z2999,(R (R (R Z7739 u30 30) u92 92) u122 122),Z2999,Z2999⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R (R Z4844 u8 8) u27 27) u91 91),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1339,Z5807,Z1339,Z1339⟩,⟨(R u109 Z2357 109),Z7075,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨Z512,(R Z5064 u78 78),Z512,Z512⟩,⟨Z1742,(R Z6244 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R Z7324 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3616⟩,⟨⟨(R Z824 u78 78),Z5238,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1943,(R Z6478 u88 88),Z1943,Z1943⟩,⟨Z2780,(R Z7455 u30 30),Z2780,Z2780⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4509 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5664 u27 27) u91 91),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z6826 u88 88),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨(R u45 Z3119 45),(R Z7782 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u87 Z340 87),Z4921,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u93 Z1498 93),Z5986,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7176 u16 16) u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3417⟩,⟨⟨(R Z588 u16 16),(R (R Z5095 u22 22) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1778,Z6296,Z1778,Z1778⟩,⟨(R Z2654 u60 60),(R (R Z7359 u16 16) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3671⟩,⟨⟨Z921,Z5272,Z921,Z921⟩,⟨(R Z1991 u70 70),(R Z6550 u92 92),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2827,(R Z7533 u30 30),Z2827,Z2827⟩,Z3879⟩⟩,⟨⟨⟨Z174,Z4704,Z174,Z174⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5683 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2236 107),(R (R Z6907 u70 70) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u1 Z414 1),(R Z4962 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1556,(R (R Z6066 u30 30) u70 70),Z1556,Z1556⟩,⟨(R u113 Z2509 113),(R Z7227 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1837,(R Z6342 u122 122),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z7390 u16 16) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3735⟩,⟨⟨(R u87 Z981 87),(R (R Z5359 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2043,(R (R Z6596 u30 30) u122 122),Z2043,Z2043⟩,⟨Z2853,(R (R Z7648 u88 88) u92 92),Z2853,Z2853⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z5378,Z992,Z992⟩,⟨Z2049,Z6638,Z2049,Z2049⟩,⟨(R Z2864 u64 64),(R (R Z7655 u30 30) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z180,(R (R Z4751 u8 8) u78 78),Z180,Z180⟩,⟨Z1219,(R (R Z5689 u27 27) u91 91),Z1219,Z1219⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z6928 u16 16) u70 70),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z446 65),Z4990,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1582,(R Z6108 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2516 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5153 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1856,(R Z6362 u92 92),Z1856,Z1856⟩,⟨(R u49 Z2699 49),(R Z7401 u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3759⟩⟩,⟨⟨⟨Z35,Z4276,Z35,Z35⟩,⟨Z1008,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1008,Z1008⟩,⟨Z2085,Z6734,Z2085,Z2085⟩,⟨(R u49 Z2902 49),(R (R Z7703 u30 30) u122 122),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z5762,Z1309,Z1309⟩,⟨(R u109 Z2319 109),(R (R Z6990 u70 70) u122 122),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z489,Z5030,Z489,Z489⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6194 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7302 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3551⟩,⟨⟨Z775,(R Z5185 u78 78),Z775,Z775⟩,⟨Z1890,Z6430,Z1890,Z1890⟩,⟨(R Z2759 u22 22),Z7438,(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4491 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5596 u27 27) u91 91),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7759 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4863 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R Z1356 u92 92) u122 122),Z5862,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R Z2381 u78 78),Z7099,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3359⟩,⟨⟨(R u43 Z530 43),(R Z5072 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1749,(R (R Z6256 u16 16) u92 92),Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5249 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1964 u46 46),Z6506,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2785,Z7476,Z2785,Z2785⟩,Z3854⟩⟩,⟨⟨⟨Z139,Z4559,Z139,Z139⟩,⟨(R u87 Z1185 87),(R (R Z5670 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2217 43),(R Z6850 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3143 109),(R Z7788 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z348,Z4933,Z348,Z348⟩,⟨(R u93 Z1513 93),Z6002,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u128 Z2481 128),(R Z7181 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3451⟩,⟨⟨Z596,(R Z5120 u78 78),Z596,Z596⟩,⟨Z1784,(R Z6310 u92 92),Z1784,Z1784⟩,⟨(R u124 Z2663 124),(R (R Z7365 u16 16) u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3683⟩,⟨⟨Z927,Z5294,Z927,Z927⟩,⟨Z1996,(R Z6570 u30 30),Z1996,Z1996⟩,⟨(R u87 Z2832 87),(R Z7578 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4157 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,Z5407,Z996,Z996⟩,⟨Z2054,Z6678,Z2054,Z2054⟩,⟨(R u128 Z2868 128),(R Z7667 u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z185,(R (R Z4759 u8 8) u78 78),Z185,Z185⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R Z5694 u27 27) u91 91),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2247 43),(R Z6939 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3239 128)⟩,⟨⟨Z465,(R (R Z4995 u27 27) u91 91),Z465,Z465⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6124 u88 88),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u49 Z2524 49),(R (R Z7255 u92 92) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5164 u78 78),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1863,Z6370,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z7409 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4356 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R Z5484 u22 22),Z1025,Z1025⟩,⟨Z2090,(R Z6754 u92 92),Z2090,Z2090⟩,⟨Z2953,(R Z7728 u122 122),Z2953,Z2953⟩⟩,⟨⟨Z256,(R (R Z4812 u8 8) u22 22),Z256,Z256⟩,⟨Z1316,Z5768,Z1316,Z1316⟩,⟨(R u109 Z2323 109),(R (R Z7004 u30 30) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩,⟨⟨Z501,Z5047,Z501,Z501⟩,⟨(R (R Z1672 u88 88) u92 92),Z6218,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨Z2575,(R (R Z7311 u16 16) u30 30),Z2575,Z2575⟩,Z3559⟩,⟨⟨Z810,(R (R Z5196 u27 27) u91 91),Z810,Z810⟩,⟨Z1913,(R Z6450 u88 88),Z1913,Z1913⟩,⟨Z2770,(R Z7442 u122 122),Z2770,Z2770⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4496 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5624,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2176 u46 46),(R Z6797 u30 30),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7764 u92 92) u122 122),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1425,(R Z5966 u16 16),Z1425,Z1425⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7139 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3378⟩,⟨⟨(R u107 Z551 107),(R Z5081 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,(R Z6264 u16 16),Z1768,Z1768⟩,⟨Z2628,(R (R Z7343 u16 16) u92 92),Z2628,Z2628⟩,Z3639⟩,⟨⟨Z883,(R (R Z5253 u27 27) u91 91),Z883,Z883⟩,⟨Z1972,Z6522,Z1972,Z1972⟩,⟨Z2792,(R Z7507 u88 88),Z2792,Z2792⟩,Z3868⟩⟩,⟨⟨⟨Z161,Z4596,Z161,Z161⟩,⟨(R u87 Z1189 87),(R (R Z5675 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2223 43),(R Z6886 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7834,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z397,Z4942,Z397,Z397⟩,⟨(R u93 Z1517 93),(R Z6022 u122 122),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2495 49),Z7191,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3456⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u107 Z1815 107),Z6318,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2669 124),(R Z7371 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3708⟩,⟨⟨(R Z934 u81 81),(R (R (R Z5315 u22 22) u27 27) u91 91),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2020,(R Z6582 u30 30),Z2020,Z2020⟩,⟨Z2841,(R Z7600 u30 30),Z2841,Z2841⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4181 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,(R Z5442 u22 22),Z1000,Z1000⟩,⟨Z2061,(R Z6713 u70 70),Z2061,Z2061⟩,⟨(R u128 Z2874 128),(R Z7675 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z191,(R Z4774 u8 8),Z191,Z191⟩,⟨(R Z1278 u27 27),(R (R Z5700 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2310 45),(R (R Z6944 u70 70) u122 122),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263⟩,⟨⟨Z472,(R (R Z5000 u27 27) u91 91),Z472,Z472⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6134 u30 30),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2528 49),(R Z7281 u122 122),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩,⟨⟨(R Z747 u16 16),(R Z5171 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1876,Z6390,Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R Z7428 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4424 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),(R Z5499 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2095,(R Z6772 u16 16),Z2095,Z2095⟩,⟨(R Z2968 u60 60),(R (R Z7736 u30 30) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R (R Z4841 u8 8) u27 27) u91 91),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1323,Z5774,Z1323,Z1323⟩,⟨(R u109 Z2327 109),(R Z7065 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3324⟩,⟨⟨(R Z508 u78 78),Z5056,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6238 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7321 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨Z820,(R (R (R Z5210 u22 22) u27 27) u91 91),Z820,Z820⟩,⟨(R u109 Z1930 109),(R (R Z6458 u30 30) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,(R Z7449 u92 92),Z2777,Z2777⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4505 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5643,Z1128,Z1128⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z6822 u88 88),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u45 Z3111 45),(R Z7778 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4915 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u93 Z1493 93),Z5978,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7164,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3388⟩,⟨⟨Z579,(R Z5087 u78 78),Z579,Z579⟩,⟨Z1772,(R Z6284 u16 16),Z1772,Z1772⟩,⟨Z2651,(R (R Z7356 u16 16) u92 92),Z2651,Z2651⟩,Z3654⟩,⟨⟨Z907,Z5269,Z907,Z907⟩,⟨Z1983,(R (R Z6536 u30 30) u92 92),Z1983,Z1983⟩,⟨(R u87 Z2817 87),(R Z7525 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3875⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4692,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1193 87),(R (R Z5680 u27 27) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2233 107),(R Z6898 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z404 u88 88),(R Z4958 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1550 93),(R (R Z6056 u70 70) u88 88),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2506 113),Z7216,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1828 107),Z6332,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2674 124),(R Z7384 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3716⟩,⟨⟨(R Z960 u27 27),(R (R Z5356 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2032,(R Z6590 u30 30),Z2032,Z2032⟩,⟨Z2847,(R (R Z7645 u88 88) u92 92),Z2847,Z2847⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4205 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1004,Z1004⟩,⟨Z2079,(R (R Z6721 u70 70) u92 92),Z2079,Z2079⟩,⟨(R u128 Z2883 128),(R (R Z7688 u30 30) u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4786 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1290,(R (R Z5707 u27 27) u91 91),Z1290,Z1290⟩,⟨(R u109 Z2314 109),(R (R Z6975 u70 70) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z478,Z5015,Z478,Z478⟩,⟨Z1630,Z6178,Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩,⟨⟨Z758,(R Z5179 u78 78),Z758,Z758⟩,⟨(R Z1885 u108 108),(R Z6410 u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2745,(R Z7434 u92 92),Z2745,Z2745⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4480 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5591 u27 27) u91 91),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6781 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3011 43),(R (R Z7752 u92 92) u122 122),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z300,(R (R (R Z4845 u8 8) u27 27) u91 91),Z300,Z300⟩,⟨Z1341,Z5809,Z1341,Z1341⟩,⟨(R u109 Z2358 109),Z7076,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R u43 Z516 43),(R Z5065 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1743,(R (R Z6246 u16 16) u88 88),Z1743,Z1743⟩,⟨(R u113 Z2603 113),(R (R Z7330 u16 16) u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3617⟩,⟨⟨(R Z825 u78 78),Z5239,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1953,(R (R Z6488 u88 88) u122 122),Z1953,Z1953⟩,⟨Z2781,(R Z7456 u30 30),Z2781,Z2781⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4511 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R Z5665 u27 27) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2212 43),(R Z6837 u122 122),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3127 u29 29),(R Z7783 u30 30),(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4925 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u93 Z1499 93),(R Z5990 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7177 u16 16),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3432⟩,⟨⟨(R Z590 u16 16),(R (R Z5098 u22 22) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,Z6298,Z1779,Z1779⟩,⟨(R u124 Z2659 124),(R (R (R Z7360 u16 16) u92 92) u122 122),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3672⟩,⟨⟨Z922,Z5275,Z922,Z922⟩,⟨(R Z1992 u70 70),(R Z6552 u92 92),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u87 Z2828 87),(R Z7534 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3880⟩⟩,⟨⟨⟨Z175,Z4716,Z175,Z175⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5685 u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2237 107),(R (R Z6915 u70 70) u122 122),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3199 128)⟩,⟨⟨Z429,(R (R Z4979 u27 27) u91 91),Z429,Z429⟩,⟨Z1558,(R (R Z6068 u30 30) u70 70),Z1558,Z1558⟩,⟨(R u113 Z2511 113),(R (R Z7236 u88 88) u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1841,(R Z6344 u122 122),Z1841,Z1841⟩,⟨(R u49 Z2687 49),(R Z7392 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3739⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z5361 u27 27) u91 91),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2044,Z6608,Z2044,Z2044⟩,⟨Z2856,(R (R Z7649 u88 88) u92 92),Z2856,Z2856⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,Z5380,Z993,Z993⟩,⟨Z2050,Z6654,Z2050,Z2050⟩,⟨(R Z2865 u64 64),(R (R Z7656 u30 30) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z181,(R (R Z4752 u8 8) u78 78),Z181,Z181⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z5691 u27 27) u91 91),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2243 43),(R (R (R Z6930 u16 16) u70 70) u122 122),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z455,(R (R Z4992 u27 27) u91 91),Z455,Z455⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z6110,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u113 Z2518 113),(R Z7250 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5155 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1858,(R Z6364 u92 92),Z1858,Z1858⟩,⟨(R u49 Z2700 49),(R Z7402 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1009,Z1009⟩,⟨Z2086,(R Z6739 u30 30),Z2086,Z2086⟩,⟨(R u113 Z2937 113),(R Z7710 u122 122),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4808 u8 8) u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z5763,Z1310,Z1310⟩,⟨(R u109 Z2320 109),(R (R (R Z6999 u70 70) u92 92) u122 122),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z495,Z5031,Z495,Z495⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6198 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7304 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3553⟩,⟨⟨Z776,(R Z5186 u78 78),Z776,Z776⟩,⟨(R u45 Z1892 45),Z6434,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,Z7439,Z2764,Z2764⟩,Z3810⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4492 u27 27) u91 91),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1071 87),(R (R Z5597 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6790,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7760 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4864 u8 8),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R (R Z1357 u92 92) u122 122),Z5864,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7109 u30 30) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3372⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R (R Z6257 u16 16) u30 30),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5250 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1967 u46 46),Z6510,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2786,(R Z7477 u122 122),Z2786,Z2786⟩,Z3855⟩⟩,⟨⟨⟨Z141,Z4568,Z141,Z141⟩,⟨(R u87 Z1186 87),(R (R Z5671 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2218 43),(R Z6851 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3145 109),(R Z7791 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z384,Z4935,Z384,Z384⟩,⟨(R u93 Z1514 93),Z6010,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2483 u108 108),(R Z7183 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3452⟩,⟨⟨Z602,(R Z5122 u78 78),Z602,Z602⟩,⟨(R u43 Z1789 43),(R Z6312 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2665 124),(R (R Z7366 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3684⟩,⟨⟨(R Z930 u81 81),Z5296,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2006,(R Z6572 u30 30),Z2006,Z2006⟩,⟨(R u87 Z2833 87),(R Z7586 u122 122),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R (R (R Z4001 u8 8) u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4159 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5408,Z997,Z997⟩,⟨Z2055,Z6690,Z2055,Z2055⟩,⟨Z2869,(R Z7668 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z186,(R (R Z4763 u8 8) u78 78),Z186,Z186⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5696 u27 27) u91 91),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u43 Z2249 43),(R Z6940 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 Z3242 128)⟩,⟨⟨Z466,(R (R Z4996 u27 27) u91 91),Z466,Z466⟩,⟨(R u93 Z1601 93),Z6126,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2525 49),(R Z7261 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z5165 u78 78),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1866,Z6374,Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R Z7423 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4364 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R Z5489 u22 22),Z1031,Z1031⟩,⟨Z2091,(R Z6762 u122 122),Z2091,Z2091⟩,⟨Z2963,(R Z7730 u122 122),Z2963,Z2963⟩⟩,⟨⟨Z265,(R (R (R Z4826 u8 8) u27 27) u91 91),Z265,Z265⟩,⟨Z1317,Z5769,Z1317,Z1317⟩,⟨(R u109 Z2324 109),(R (R Z7005 u30 30) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩,⟨⟨Z505,Z5049,Z505,Z505⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6222,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7314 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3581⟩,⟨⟨Z811,Z5198,Z811,Z811⟩,⟨(R u109 Z1918 109),(R Z6452 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2773,(R (R Z7444 u30 30) u92 92),Z2773,Z2773⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4497 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5625,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z2177 u46 46),Z6801,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R Z7772 u30 30),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩⟩,⟨⟨Z330,(R Z4911 u78 78),Z330,Z330⟩,⟨Z1427,Z5970,Z1427,Z1427⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7140 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3380⟩,⟨⟨(R u107 Z556 107),(R Z5082 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1769,(R Z6266 u16 16),Z1769,Z1769⟩,⟨Z2638,(R (R Z7351 u16 16) u122 122),Z2638,Z2638⟩,Z3641⟩,⟨⟨(R Z904 u22 22),(R (R Z5254 u27 27) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1975,(R Z6526 u122 122),Z1975,Z1975⟩,⟨Z2795,(R Z7512 u92 92),Z2795,Z2795⟩,Z3870⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4624,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1190 87),(R (R Z5676 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2224 43),(R Z6887 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3158,Z7837,Z3158,Z3158⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4946,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u93 Z1518 93),(R (R Z6038 u16 16) u70 70),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2496 49),(R Z7192 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3458⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u107 Z1818 107),Z6322,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2671 124),(R (R Z7375 u16 16) u122 122),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3710⟩,⟨⟨Z936,(R (R Z5340 u27 27) u91 91),Z936,Z936⟩,⟨Z2021,(R Z6584 u30 30),Z2021,Z2021⟩,⟨Z2843,(R (R Z7633 u88 88) u92 92),Z2843,Z2843⟩,(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4183 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1001,Z1001⟩,⟨Z2063,(R Z6714 u70 70),Z2063,Z2063⟩,⟨(R u128 Z2877 128),(R Z7678 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z194,(R Z4775 u8 8),Z194,Z194⟩,⟨(R Z1279 u29 29),(R (R Z5701 u27 27) u91 91),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2311 45),(R (R Z6950 u30 30) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z475,(R (R Z5001 u27 27) u91 91),Z475,Z475⟩,⟨(R u93 Z1614 93),(R Z6136 u30 30),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2529 49),(R Z7288 u122 122),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3522⟩,⟨⟨(R Z748 u16 16),(R Z5173 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1879,(R Z6394 u122 122),Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R Z7429 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5588 u27 27) u91 91),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2096,(R Z6775 u16 16),Z2096,Z2096⟩,⟨(R Z2970 u60 60),(R (R Z7737 u30 30) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R (R Z4842 u8 8) u27 27) u91 91),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1327,Z5778,Z1327,Z1327⟩,⟨(R u109 Z2328 109),Z7068,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325⟩,⟨⟨(R Z510 u78 78),(R Z5057 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6240 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3614⟩,⟨⟨Z821,(R (R Z5235 u27 27) u91 91),Z821,Z821⟩,⟨(R u109 Z1931 109),(R (R Z6460 u30 30) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2778,(R Z7450 u92 92),Z2778,Z2778⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4507 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,Z5652,Z1130,Z1130⟩,⟨(R Z2203 u108 108),(R Z6823 u88 88),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u45 Z3113 45),(R Z7779 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z335,(R Z4916 u78 78),Z335,Z335⟩,⟨(R u93 Z1494 93),(R Z5982 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z7173 u16 16),Z2435,Z2435⟩,Z3403⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1774,(R (R Z6286 u16 16) u122 122),Z1774,Z1774⟩,⟨(R Z2652 u60 60),(R (R Z7357 u16 16) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3658⟩,⟨⟨(R Z908 u22 22),Z5270,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1986,(R Z6542 u92 92),Z1986,Z1986⟩,⟨(R u87 Z2820 87),(R Z7526 u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3876⟩⟩,⟨⟨⟨Z172,Z4693,Z172,Z172⟩,⟨(R u87 Z1194 87),(R (R Z5681 u27 27) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2234 107),(R (R Z6901 u16 16) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4959 u22 22),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u93 Z1552 93),(R (R Z6062 u70 70) u92 92),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2507 113),(R Z7217 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1830 107),Z6334,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2677,(R Z7388 u16 16),Z2677,Z2677⟩,Z3719⟩,⟨⟨(R u87 Z968 87),(R (R Z5357 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2038,(R Z6592 u30 30),Z2038,Z2038⟩,⟨Z2850,(R (R Z7646 u88 88) u92 92),Z2850,Z2850⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4207 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1005,Z1005⟩,⟨Z2080,(R Z6724 u70 70),Z2080,Z2080⟩,⟨(R Z2889 u88 88),(R Z7690 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z4787 u8 8) u27 27) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u93 Z1299 93),Z5753,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),(R (R Z6976 u70 70) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z479,Z5020,Z479,Z479⟩,⟨(R (R Z1646 u16 16) u30 30),Z6182,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2549 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩,⟨⟨Z772,(R Z5181 u78 78),Z772,Z772⟩,⟨(R Z1887 u108 108),(R Z6414 u30 30),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2746,(R Z7435 u30 30),Z2746,Z2746⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4484 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5592 u27 27) u91 91),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6783 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3016 43),(R Z7754 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z315,(R (R (R Z4847 u8 8) u27 27) u91 91),Z315,Z315⟩,⟨Z1350,Z5853,Z1350,Z1350⟩,⟨(R u109 Z2360 109),Z7079,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R u43 Z519 43),(R Z5066 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1744,(R (R Z6248 u16 16) u88 88),Z1744,Z1744⟩,⟨(R u113 Z2604 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3618⟩,⟨⟨(R Z826 u78 78),Z5240,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1956,(R Z6494 u92 92),Z1956,Z1956⟩,⟨Z2782,(R (R Z7459 u30 30) u122 122),Z2782,Z2782⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4512 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5666 u27 27) u91 91),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u43 Z2213 43),(R (R Z6839 u30 30) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3137 109),(R Z7784 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z343 87),Z4927,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1503 93),(R Z5992 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7178 u16 16) u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3433⟩,⟨⟨(R Z591 u16 16),(R (R Z5100 u22 22) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,(R Z6304 u88 88),Z1780,Z1780⟩,⟨Z2660,(R (R Z7362 u16 16) u30 30),Z2660,Z2660⟩,Z3675⟩,⟨⟨Z923,Z5276,Z923,Z923⟩,⟨(R Z1993 u70 70),(R Z6554 u92 92),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u87 Z2829 87),(R Z7535 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3881⟩⟩,⟨⟨⟨Z176,Z4732,Z176,Z176⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5686 u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2238 107),(R (R Z6917 u16 16) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4984,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1563,(R Z6072 u70 70),Z1563,Z1563⟩,⟨(R u113 Z2512 113),(R Z7238 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨(R u109 Z657 109),(R Z5150 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,Z6350,Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R (R Z7393 u16 16) u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3741⟩,⟨⟨Z989,(R (R Z5362 u27 27) u91 91),Z989,Z989⟩,⟨Z2046,Z6614,Z2046,Z2046⟩,⟨Z2859,(R (R (R Z7650 u88 88) u92 92) u122 122),Z2859,Z2859⟩,(R (R Z4132 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4152 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z994,Z5382,Z994,Z994⟩,⟨Z2051,Z6658,Z2051,Z2051⟩,⟨(R Z2866 u64 64),(R (R Z7657 u30 30) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z182,(R (R (R Z4753 u8 8) u22 22) u78 78),Z182,Z182⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5692 u27 27) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2244 43),(R Z6932 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z459,(R (R Z4993 u27 27) u91 91),Z459,Z459⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),Z6112,(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7251 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3498⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5156 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1859,(R Z6366 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2708 113),Z7405,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4340 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R Z5481 u22 22),Z1018,Z1018⟩,⟨Z2087,Z6745,Z2087,Z2087⟩,⟨(R Z2942 u122 122),(R Z7716 u122 122),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4809 u8 8) u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,Z5764,Z1311,Z1311⟩,⟨(R u109 Z2321 109),(R (R Z7002 u30 30) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z499,Z5032,Z499,Z499⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6206,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩,⟨⟨Z808,(R Z5188 u78 78),Z808,Z808⟩,⟨(R u45 Z1904 45),Z6438,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2768,Z7440,Z2768,Z2768⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R (R Z4493 u27 27) u91 91),Z88,Z88⟩,⟨(R u87 Z1072 87),Z5610,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2155,(R Z6794 u88 88),Z2155,Z2155⟩,⟨(R u107 Z3037 107),(R (R Z7761 u92 92) u122 122),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4866 u8 8),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R (R Z1359 u92 92) u122 122),Z5865,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7126 u122 122),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3373⟩,⟨⟨(R u107 Z545 107),(R Z5078 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,(R (R Z6258 u16 16) u30 30),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5251 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1969 u46 46),Z6514,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2787,(R (R Z7502 u88 88) u92 92),Z2787,Z2787⟩,Z3861⟩⟩,⟨⟨⟨Z149,Z4584,Z149,Z149⟩,⟨(R u87 Z1187 87),(R (R Z5673 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2221 43),(R Z6852 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7792 u30 30) u122 122),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z386,Z4939,Z386,Z386⟩,⟨(R u93 Z1515 93),Z6014,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2490 49),(R Z7184 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨(R Z613 u108 108),(R Z5125 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u43 Z1801 43),(R Z6314 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2666,(R (R Z7367 u16 16) u30 30),Z2666,Z2666⟩,Z3686⟩,⟨⟨(R Z932 u81 81),Z5302,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2017,(R Z6574 u30 30),Z2017,Z2017⟩,⟨Z2834,(R (R Z7595 u92 92) u122 122),Z2834,Z2834⟩,(R (R (R Z4003 u8 8) u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4168 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5410,Z998,Z998⟩,⟨Z2057,(R Z6694 u122 122),Z2057,Z2057⟩,⟨(R u128 Z2871 128),(R Z7673 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z187,(R (R Z4769 u8 8) u22 22),Z187,Z187⟩,⟨(R (R Z1275 u27 27) u29 29),(R (R Z5697 u27 27) u91 91),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨(R u43 Z2251 43),(R Z6941 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 Z3246 128)⟩,⟨⟨Z470,(R (R Z4997 u27 27) u91 91),Z470,Z470⟩,⟨(R u87 Z1606 87),(R Z6130 u92 92),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2526 49),(R (R Z7263 u30 30) u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3517⟩,⟨⟨Z724,(R Z5167 u78 78),Z724,Z724⟩,⟨Z1873,Z6382,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4421 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5495 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2093,(R Z6766 u16 16),Z2093,Z2093⟩,⟨Z2964,(R (R Z7734 u30 30) u92 92),Z2964,Z2964⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R (R (R Z4839 u8 8) u27 27) u91 91),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1321,Z5770,Z1321,Z1321⟩,⟨(R u109 Z2325 109),(R (R Z7006 u30 30) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3321⟩,⟨⟨(R Z506 u78 78),Z5050,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6226 u122 122),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7317 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3606⟩,⟨⟨Z812,Z5200,Z812,Z812⟩,⟨(R u109 Z1924 109),(R (R Z6454 u88 88) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2774,(R Z7447 u92 92),Z2774,Z2774⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4499 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5637,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R Z2178 u46 46),(R (R Z6819 u88 88) u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3105,(R Z7776 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z331,(R Z4913 u78 78),Z331,Z331⟩,⟨Z1430,Z5972,Z1430,Z1430⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7141 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3382⟩,⟨⟨(R Z559 u91 91),(R Z5083 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1770,(R Z6276 u16 16),Z1770,Z1770⟩,⟨Z2647,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2647,Z2647⟩,Z3652⟩,⟨⟨(R Z905 u22 22),(R (R Z5256 u27 27) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1980,(R Z6528 u122 122),Z1980,Z1980⟩,⟨Z2804,(R Z7520 u122 122),Z2804,Z2804⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4676,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1191 87),(R (R Z5678 u27 27) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2225 43),(R (R Z6889 u70 70) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7843,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4953 u22 22),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u93 Z1546 93),(R (R Z6040 u16 16) u70 70),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u49 Z2497 49),(R Z7193 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u107 Z1819 107),Z6326,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2672 124),(R Z7377 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3712⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5353 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2025,(R Z6586 u30 30),Z2025,Z2025⟩,⟨Z2844,(R (R Z7641 u88 88) u122 122),Z2844,Z2844⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4184 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1002,Z1002⟩,⟨Z2066,(R Z6716 u70 70),Z2066,Z2066⟩,⟨Z2878,(R Z7679 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z195 1),(R Z4779 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R Z5703 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R (R Z6972 u70 70) u88 88) u92 92),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z476,Z5013,Z476,Z476⟩,⟨(R u87 Z1618 87),(R Z6170 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2530 49),(R Z7293 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3524⟩,⟨⟨(R Z749 u16 16),(R Z5176 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,(R Z6402 u88 88),Z1882,Z1882⟩,⟨Z2731,(R Z7431 u88 88),Z2731,Z2731⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4448,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5589 u27 27) u91 91),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2100,(R (R Z6777 u16 16) u122 122),Z2100,Z2100⟩,⟨(R Z2972 u60 60),(R (R Z7738 u30 30) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4843 u8 8) u27 27) u91 91),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1338,Z5779,Z1338,Z1338⟩,⟨(R u109 Z2356 109),Z7071,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1731,(R Z6242 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩,⟨⟨Z823,Z5237,Z823,Z823⟩,⟨Z1939,(R Z6476 u88 88),Z1939,Z1939⟩,⟨Z2779,(R (R Z7451 u92 92) u122 122),Z2779,Z2779⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4508 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z5663 u27 27) u91 91),Z1139,Z1139⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z6824 u88 88),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨(R u45 Z3117 45),(R (R Z7780 u30 30) u122 122),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4920 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u93 Z1497 93),(R Z5984 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7175 u16 16),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3412⟩,⟨⟨(R Z587 u16 16),(R (R Z5094 u22 22) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1775,Z6294,Z1775,Z1775⟩,⟨(R Z2653 u60 60),(R (R Z7358 u16 16) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3661⟩,⟨⟨Z920,Z5271,Z920,Z920⟩,⟨Z1990,(R Z6546 u92 92),Z1990,Z1990⟩,⟨(R u87 Z2823 87),(R (R Z7529 u92 92) u122 122),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3878⟩⟩,⟨⟨⟨Z173,Z4695,Z173,Z173⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5682 u27 27) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2235 107),(R Z6906 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z406,(R Z4960 u22 22),Z406,Z406⟩,⟨(R u93 Z1554 93),(R (R Z6064 u70 70) u92 92),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2508 113),(R Z7225 u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1833,Z6338,Z1833,Z1833⟩,⟨Z2681,(R Z7389 u16 16),Z2681,Z2681⟩,Z3733⟩,⟨⟨(R u87 Z969 87),(R (R Z5358 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2041,(R (R Z6594 u30 30) u122 122),Z2041,Z2041⟩,⟨Z2852,(R (R Z7647 u88 88) u92 92),Z2852,Z2852⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4208 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1006,Z1006⟩,⟨Z2082,(R (R Z6729 u70 70) u122 122),Z2082,Z2082⟩,⟨Z2893,(R Z7693 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z206 1),(R Z4789 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1304 u81 81) u91 91),Z5754,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u109 Z2316 109),(R (R Z6979 u70 70) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z483,Z5028,Z483,Z483⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6186 u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7299 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩,⟨⟨Z773,(R Z5182 u78 78),Z773,Z773⟩,⟨(R Z1888 u108 108),Z6422,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2748,Z7436,Z2748,Z2748⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4488 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5593 u27 27) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6784 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7755 u92 92),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z318,(R (R (R Z4848 u8 8) u27 27) u91 91),Z318,Z318⟩,⟨(R Z1354 u92 92),Z5856,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7086 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩,⟨⟨(R u43 Z521 43),(R Z5068 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1746,(R Z6250 u16 16),Z1746,Z1746⟩,⟨(R u113 Z2605 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩,⟨⟨(R Z827 u78 78),Z5242,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1959,(R Z6498 u30 30),Z1959,Z1959⟩,⟨Z2783,Z7468,Z2783,Z2783⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4556,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5667 u27 27) u91 91),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u43 Z2214 43),(R (R Z6846 u92 92) u122 122),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3139 109),(R (R Z7785 u30 30) u122 122),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u87 Z345 87),Z4929,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u93 Z1509 93),(R Z5994 u30 30),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u128 Z2475 128),(R (R Z7179 u16 16) u30 30),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3434⟩,⟨⟨Z592,(R (R (R Z5115 u27 27) u78 78) u91 91),Z592,Z592⟩,⟨Z1781,Z6306,Z1781,Z1781⟩,⟨Z2661,(R (R Z7363 u16 16) u30 30),Z2661,Z2661⟩,Z3680⟩,⟨⟨Z924,Z5278,Z924,Z924⟩,⟨(R Z1994 u70 70),(R Z6558 u92 92),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2830,(R (R Z7568 u88 88) u92 92),Z2830,Z2830⟩,Z3882⟩⟩,⟨⟨⟨Z178,(R (R (R Z4739 u8 8) u27 27) u91 91),Z178,Z178⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5687 u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2239 107),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3211⟩,⟨⟨(R u65 Z437 65),Z4985,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1571 u78 78),(R (R Z6096 u70 70) u122 122),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2513 113),Z7244,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩,⟨⟨(R u109 Z659 109),(R Z5151 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,(R Z6356 u88 88),Z1850,Z1850⟩,⟨(R u49 Z2692 49),(R Z7399 u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3756⟩,⟨⟨Z990,Z5374,Z990,Z990⟩,⟨Z2047,Z6616,Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R (R Z7653 u30 30) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4140 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26413 ok26413)
