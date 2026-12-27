import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 99517145063557) (lf 900812289282998296) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 14161117196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 1153052358302613552) (lf 16846282987) (lf 16846282987))) (node (node (lf 40134926082057) (lf 107212987154456) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115115) (lf 900814488306286620) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871693) (lf 828759097586614280) (lf 130305886871693) (lf 130305886871693)) (lf 134706416615636)) (node (node (lf 10671480971) (lf 900827140340645946) (lf 10671480971) (lf 10671480971)) (node (lf 11879686313) (lf 7084387480700872769566) (lf 11879686313) (lf 11879686313)) (node (lf 1728663) (lf 8707655914397899292686) (lf 1728663) (lf 1728663)) (lf 3178761)) (node (node (lf 253975) (lf 6862945479326081286160) (lf 253975) (lf 253975)) (node (lf 102816351084699) (lf 927836089560449068) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 8707908128071660404772) (lf 1925315) (lf 1925315)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 98964368424984) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 950363986791481392) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 127555697705040) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739467) (lf 107213926793244) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 918836583665713180) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 1098953083654373384) (lf 131405532717199) (lf 131405532717199)) (lf 8389615723)) (node (node (lf 44533509398537) (lf 954870336271843392) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213615283) (lf 918821193724297246) (lf 133603213615283) (lf 133603213615283)) (node (lf 761939) (lf 96766955749396) (lf 761939) (lf 761939)) (lf 3522833)) (node (node (lf 10671579283) (lf 7084387473004291375120) (lf 10671579283) (lf 10671579283)) (node (lf 8523341883) (lf 900818889842688052) (lf 8523341883) (lf 8523341883)) (node (lf 16443580645) (lf 134151559610406) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 89619861889040) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 954873077803057176) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 778320) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976881) (lf 2097232) (lf 7449976881) (lf 7449976881))) (node (node (lf 42333143965709) (lf 774708756708950046) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879637135) (lf 954875276826345500) (lf 11879637135) (lf 11879637135)) (node (lf 1728595) (lf 828755799320117260) (lf 1728595) (lf 1728595)) (lf 1711436585663037532)) (node (node (lf 3422724115) (lf 79166716444688) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 810740300225347624) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 1071938082557263892) (lf 1663131) (lf 1663131)) (lf 3522845)) (node (node (lf 10551960982613777399822) (lf 9371864802941729341456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 918836586887086138) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 17181261866) (lf 15638257863) (lf 15638257863)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 864770297789153296) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 927828389891653660) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893214411) (lf 7231754255613330292744) (lf 13893214411) (lf 13893214411)) (node (lf 16443662515) (lf 1062977062656868432) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 954855485616971816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953479747289230) (lf 756691607138664478) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1098997070630109380) (lf 134149814779916) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1153061709118554302)) (node (node (lf 83418980732527781374738436) (lf 837748699420655632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288703145) (lf 9371864816135868874792) (lf 106115288703145) (lf 106115288703145)) (node (lf 942181) (lf 97867541135396) (lf 942181) (lf 942181)) (lf 3457321)) (node (node (lf 417827) (lf 139646432673816) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 927847084676726848) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 855780691592855600) (lf 128108474212521) (lf 128108474212521)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 864785690750451736) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 950349691261059092) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 129754318340146) (lf 15772246187) (lf 15772246187))) (node (node (lf 110510650499207) (lf 107214866432024) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 94566321848348) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049612) (lf 12349145096) (lf 129756131049612) (lf 129756131049612)) (lf 134705476960436)) (node (node (lf 13892837519) (lf 102262903431226) (lf 13892837519) (lf 13892837519)) (node (lf 11879653521) (lf 7822257243650597011486) (lf 11879653521) (lf 11879653521)) (node (lf 1108004269683425430) (lf 9530114062) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3178765)) (node (node (lf 1261021641035644936) (lf 7822176171160722800656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1126004372998078618) (lf 1144008871808827436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1597603) (lf 96768163708966) (lf 1597603) (lf 1597603)) (lf 3506487))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 918836583665713176) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 1044951123838697520) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1062977067757174888) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 102259078152220) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 1144016568389681180) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855776862350) (lf 6493893502061884063756) (lf 130855776862350) (lf 130855776862350)) (lf 8523833403)) (node (node (lf 10035389090457605734408) (lf 109964250021960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089970077883973778) (lf 954849990743326750) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778315) (lf 97866467393556) (lf 778315) (lf 778315)) (lf 3326229)) (node (node (lf 12550627467) (lf 7822257235954015617040) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117051) (lf 954862085371232308) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906676933) (lf 8781695105466144456742) (lf 15906676933) (lf 15906676933)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 79169333723152) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 1144026463994478616) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874296258756) (lf 16376291444) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315726417) (lf 17181769832) (lf 7315726417) (lf 7315726417))) (node (node (lf 81000833945388945089052676) (lf 900806791725080606) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468623) (lf 113258019799068) (lf 16040468623) (lf 16040468623)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 837748699420622864) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 7822257249148155150376) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 828753601907441700) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 12819095707) (lf 1143993478646038544) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 954865383906115642) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 101166881570864) (lf 16040911015) (lf 16040911015)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 900827137522073616) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 774711497837576220) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056519836713138) (lf 1071986461069115472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891648401540) (lf 837768497676632116) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 7527046288075924013086) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1071933684510752780) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249059008)) (node (node (lf 117110136283269) (lf 954842291477118992) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532881064) (lf 9371756731943835041836) (lf 105565532881064) (lf 105565532881064)) (node (lf 876611) (lf 104464611000356) (lf 876611) (lf 876611)) (lf 3244331)) (node (node (lf 1466531) (lf 837756396002066456) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 1144019866925105216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 8707746005082144538672) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 954857684640038936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 950363985986175012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 13154844740) (lf 8389501005) (lf 8389501005))) (node (node (lf 110512261111941) (lf 116561319460888) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964941) (lf 900818886352863260) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523106831) (lf 107761266884616) (lf 44535523106831) (lf 44535523106831)) (lf 206715971502168)) (node (node (lf 26939175854093) (lf 900825489529700416) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446778294416) (lf 7527136360068471586846) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973385241) (lf 17181032462) (lf 5973385241) (lf 5973385241)) (lf 3162383)) (node (node (lf 1261056275853262856) (lf 7822194185559232315408) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1564735) (lf 7822257255745224917044) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 12349390886) (lf 7047258149) (lf 7047258149)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 1144016568389681176) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 1728696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943823) (lf 17181425726) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 109964249595932) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 954868679756480540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523155985) (lf 1152999579327774732) (lf 44535523155985) (lf 44535523155985)) (lf 16846315707)) (node (node (lf 9731956873) (lf 112163273277516) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 7084324435803647606824) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 9932767252) (lf 1007691) (lf 1007691)) (lf 3473689)) (node (node (lf 10478164980977407000588) (lf 7527136352371890192400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 7527136375461634375738) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 12349423658) (lf 15369543845) (lf 15369543845)) (lf 3375433))) (node (node (node (lf 1105927) (lf 878288798419763216) (lf 1105927) (lf 1105927)) (node (lf 97318121808009) (lf 139646433460248) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874296258696) (lf 129756532932688) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657385143260479568) (lf 134156391448686) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95117487743115) (lf 954870333990141982) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819193999) (lf 139646433460252) (lf 12819193999) (lf 12819193999)) (node (lf 64327135043605) (lf 12349177868) (lf 64327135043605) (lf 64327135043605)) (lf 141304358985919)) (node (node (lf 1220629) (lf 927820693310210064) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 7527136365566029725736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369885) (lf 8781397866791225835556) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 12953313425) (lf 98959536390168) (lf 12953313425) (lf 12953313425)) (node (lf 12953526449) (lf 7822320312737077985344) (lf 12953526449) (lf 12953526449)) (node (lf 1908841) (lf 104465416306736) (lf 1908841) (lf 1908841)) (lf 3342673))) (node (node (node (lf 13745036271623) (lf 954842291477438480) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736873683535806474) (lf 900812289282998300) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928551661581) (lf 7231862342004387381256) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566549) (lf 1153055660595642472) (lf 8389566549) (lf 8389566549))) (node (node (lf 43432789794823) (lf 954870335466537012) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416605713) (lf 6862999530218191224862) (lf 35737416605713) (lf 35737416605713)) (node (lf 581655) (lf 1153051256375050252) (lf 581655) (lf 581655)) (lf 3252619)) (node (node (lf 954862087049461892) (lf 6346391609265000529936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 67623924949035) (lf 7600923344060025405484) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 129753378816036) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 927828389891653656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 954875279510765644) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 1098975073886928944) (lf 7449976939) (lf 7449976939)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 864790088797028376) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 1071972720797663268) (lf 13893165191) (lf 13893165191)) (node (lf 130307900154029) (lf 15973417070) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7379454313395251101828) (lf 92369915805724) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 98964368424988) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 130851011411976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 25233784920)) (node (node (lf 44533509398543) (lf 918841539252813888) (lf 44533509398543) (lf 44533509398543)) (node (lf 3959840787) (lf 9371810767442782191646) (lf 3959840787) (lf 3959840787)) (node (lf 1777877) (lf 8781713106670514438158) (lf 1777877) (lf 1777877)) (lf 3326223)) (node (node (lf 3959660571) (lf 7084360451406527102992) (lf 3959660571) (lf 3959660571)) (node (lf 4362592287) (lf 7822284277342989189172) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 11140726822) (lf 7852564549) (lf 7852564549)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331913224) (lf 954868679756480536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99135754527527676485861384) (lf 14161526846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114718415) (lf 15570108496) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 11879669927) (lf 954873077803057180) (lf 11879669927) (lf 11879669927)) (node (lf 5436448841) (lf 738667310071709708) (lf 5436448841) (lf 5436448841)) (lf 1711436586065756268)) (node (node (lf 97316510998665) (lf 116561319788628) (lf 97316510998665) (lf 97316510998665)) (node (lf 1387172460461703188) (lf 774711503206318120) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728715) (lf 9002866873271107174420) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 1279072873654419468) (lf 9371810759746200797200) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 127554758180906) (lf 7449927719) (lf 7449927719)) (lf 3539273))) (node (node (node (lf 2617368583) (lf 837759150552727568) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 837756396002066460) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 1099008065611399276) (lf 7181279307) (lf 7181279307)) (node (lf 1657384043480219696) (lf 140750239694910) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112709673787525) (lf 1144021518340046878) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040386703) (lf 7084306415907579953182) (lf 16040386703) (lf 16040386703)) (node (lf 102762974708232082422267924) (lf 9395896332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 140204578889967)) (node (node (lf 29139004497941) (lf 711647907975233552) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228276263) (lf 9371810772940340330536) (lf 4228276263) (lf 4228276263)) (node (lf 2105561) (lf 96768029491236) (lf 2105561) (lf 2105561)) (lf 3162407)) (node (node (lf 12886196368) (lf 112155286536216) (lf 12886196368) (lf 12886196368)) (node (lf 1153027620231119024) (lf 7822338327135587500096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 860201) (lf 129754184122416) (lf 860201) (lf 860201)) (lf 3473749))) (node (node (node (lf 40133852209157) (lf 1143993478645571600) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772000427) (lf 1144006672784883740) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 91268592222216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727329169461)) (node (node (lf 9731956871) (lf 864793387331960867) (lf 9731956871) (lf 9731956871)) (node (lf 4362477609) (lf 7600869293167915466782) (lf 4362477609) (lf 4362477609)) (node (lf 2023641) (lf 91268994875406) (lf 2023641) (lf 2023641)) (lf 3326211)) (node (node (lf 1677910035) (lf 7822131135164449013776) (lf 1677910035) (lf 1677910035)) (node (lf 105015911276715) (lf 900814491796176940) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990887) (lf 855774094523088932) (lf 1990887) (lf 1990887)) (lf 3227955)) (node (node (lf 88255274414894044026257412) (lf 774711497837576216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 9371900865823608832078) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 9003056039848619868208) (lf 16040960235) (lf 16040960235)) (lf 3260771))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 954855485616750616) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1044951121422778380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 1153055656837546032) (lf 16040943819) (lf 16040943819))) (node (node (lf 79791760605864921497911300) (lf 98966985670680) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 918828887084204060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 96766150443016) (lf 130305886822541) (lf 130305886822541)) (lf 134706416615604)) (node (node (lf 10671480967) (lf 954865386523361338) (lf 10671480967) (lf 10671480967)) (node (lf 12953460909) (lf 7379535385880762466334) (lf 12953460909) (lf 12953460909)) (node (lf 2023623) (lf 12349194254) (lf 2023623) (lf 2023623)) (lf 3211529)) (node (node (lf 10671546515) (lf 7084306408210998558736) (lf 10671546515) (lf 10671546515)) (node (lf 138001260109995) (lf 9371873825534146887724) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 8781695104366632828964) (lf 1925283) (lf 1925283)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1144013269854748696) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 950367285326413872) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833036972) (lf 129754720993360) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 2885787659) (lf 98966985670684) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 927843783054671900) (lf 130303739125925) (lf 130303739125925)) (node (lf 130855776895174) (lf 8707908112678497615880) (lf 130855776895174) (lf 130855776895174)) (lf 8389615675)) (node (node (lf 10035389073414974177288) (lf 105564056027200) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213598867) (lf 9371864810638310735902) (lf 133603213598867) (lf 133603213598867)) (node (lf 761931) (lf 8560081965106489327636) (lf 761931) (lf 761931)) (lf 3178773)) (node (node (lf 10671579275) (lf 7379535378184181071888) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 9371864822732938641460) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241477) (lf 17181229094) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 79169333690384) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222823) (lf 109959484866584) (lf 101716705222823) (lf 101716705222823)) (node (lf 119310502109321) (lf 15570985064) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944145) (lf 129757942218856) (lf 7449944145) (lf 7449944145))) (node (node (lf 42334217707533) (lf 810737553727979550) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040468647) (lf 112158508154908) (lf 16040468647) (lf 16040468647)) (node (lf 696403) (lf 93467883945996) (lf 696403) (lf 696403)) (lf 2089087)) (node (node (lf 10134659219) (lf 711647907975200784) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 9371756729744811786280) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056347) (lf 1153049057888632852) (lf 2056347) (lf 2056347)) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 7822347307946563190800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475369008) (lf 9371864826031473524794) (lf 21475369008) (lf 21475369008)) (node (lf 15638257831) (lf 97868346441776) (lf 15638257831) (lf 15638257831)) (lf 3490125))) (node (node (node (lf 10134610055) (lf 878307490117713936) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 954849988058529820) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772262603) (lf 6493893499862860808200) (lf 15772262603) (lf 15772262603)) (node (lf 16846348531) (lf 1071984262045827152) (lf 16846348531) (lf 16846348531))) (node (node (lf 7527046280383705464964) (lf 918841537910636588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731369614) (lf 9371702681051725103134) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 972894631594852500) (lf 17181016076) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153061708850118846)) (node (node (lf 83418980840614172431630340) (lf 864770297587531792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12886417588) (lf 9371900844932887904296) (lf 12886417588) (lf 12886417588)) (node (lf 827459) (lf 12349374500) (lf 827459) (lf 827459)) (lf 3522857)) (node (node (lf 1351843) (lf 756691601501437976) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9371873836529263165504) (lf 1663171) (lf 1663171)) (node (lf 128108541542600) (lf 8560145030894435418160) (lf 128108541542600) (lf 128108541542600)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 900814488306286616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302198343) (lf 14161182740) (lf 5302198343) (lf 5302198343)) (node (lf 9224444023324234301610) (lf 134152364916786) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111943) (lf 107215269134360) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062962225558880396) (lf 1044936277747367944) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114783987)) (node (node (lf 7600770206283894702214) (lf 107214866972730) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 837756400431480862) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 10330573011789929414664) (lf 756683910557270032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 7084387492795500675124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8929278100447367282850) (lf 792724799251415078) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 927843783054671896) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 1062965522348212272) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735119) (lf 1071986466035187820) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 107214866432028) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 900825483422728220) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071970524325265550) (lf 828740406157099020) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114816755)) (node (node (lf 79724190736521) (lf 954875276826345507) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 9371900839435329765406) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 680011) (lf 9002812830075578630164) (lf 680011) (lf 680011)) (lf 3375385)) (node (node (lf 837756402512576650) (lf 837748703850086416) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575583) (lf 9371900851529957670964) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 96768432144426) (lf 15906676901) (lf 15906676901)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 107212047613968) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 113258019799064) (lf 128105521160359) (lf 128105521160359)) (node (lf 972888033719779464) (lf 2097363) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315726385) (lf 130857722298476) (lf 7315726385) (lf 7315726385))) (node (node (lf 81000834017446539126980612) (lf 900827138461597726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819194023) (lf 1144027563506122780) (lf 12819194023) (lf 12819194023)) (node (lf 1990867) (lf 8707655913298387664908) (lf 1990867) (lf 1990867)) (lf 14093884496544365527102)) (node (node (lf 12013723795) (lf 864770297587499024) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 837761897989619752) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 91270471270436) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 10671546511) (lf 86863432089624) (lf 10671546511) (lf 10671546511)) (node (lf 12953575601) (lf 9371900854828492554298) (lf 12953575601) (lf 12953575601)) (node (lf 16577781927) (lf 1044936280431722544) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 918841536031588368) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 810740295393411100) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 140753461166160) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 864790095440904244) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 7600833264370896437278) (lf 35737416605737) (lf 35737416605737)) (node (lf 778329) (lf 1098955282677628940) (lf 778329) (lf 778329)) (lf 3162371)) (node (node (lf 98966046916740) (lf 79173158928400) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 837764097012875308) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 107763145932836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260715)) (node (node (lf 1351717) (lf 864777994168942616) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7822338331533634011208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541313192) (lf 1044931877553176624) (lf 128108541313192) (lf 128108541313192)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 94566321848344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 855774095529721892) (lf 13893181639) (lf 13893181639)) (node (lf 8389500973) (lf 1507408) (lf 8389500973) (lf 8389500973))) (node (node (lf 110512261177481) (lf 13087244312) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 918833285130780700) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 9127460872) (lf 61028331806735) (lf 61028331806735)) (lf 25233883240)) (node (node (lf 44531361898509) (lf 900825483422752832) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 7600923336363444011038) (lf 1466419) (lf 1466419)) (node (lf 729161) (lf 1044913185855504398) (lf 729161) (lf 729161)) (lf 3211535)) (node (node (lf 1261056275853246472) (lf 774698309066784784) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362592315) (lf 837768495059386420) (lf 4362592315) (lf 4362592315)) (node (lf 7852630117) (lf 101166210482214) (lf 7852630117) (lf 7852630117)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 900825483422728216) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754491495030974873608) (lf 1507423) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140203773452495) (lf 13153992772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476885643) (lf 112163272884252) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 105561438289948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465225) (lf 81373255860236) (lf 5436465225) (lf 5436465225)) (lf 16846250171)) (node (node (lf 97316511015049) (lf 954876383787122766) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412517) (lf 7379472340983537303592) (lf 64324987412517) (lf 64324987412517)) (node (lf 614427) (lf 129752305074196) (lf 614427) (lf 614427)) (lf 3490073)) (node (node (lf 1279072873654468628) (lf 7600923328666862616592) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200551866527) (lf 7600923351756606799930) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041038983332) (lf 104465013653546) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408201))) (node (node (node (lf 1006706695) (lf 810727101253836816) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289445) (lf 756691601501437980) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874296242312) (lf 1062977069569114216) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1657385143260479536) (lf 17181818990) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112709673787531) (lf 86869740380190) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583339) (lf 6346436652957855711262) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632900) (lf 101164465651724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358953199)) (node (node (lf 15944596496403) (lf 954842291477086224) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296319124) (lf 7600923341861002149928) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 93469494558756) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 1302673) (lf 102258473926680) (lf 1302673) (lf 1302673)) (node (lf 141300197695665) (lf 900825486912454720) (lf 141300197695665) (lf 141300197695665)) (node (lf 860263) (lf 107763951239216) (lf 860263) (lf 860263)) (lf 3375445))) (node (node (node (lf 40133852209159) (lf 954870333050617872) (lf 40133852209159) (lf 40133852209159)) (node (lf 90068884532266470469812234) (lf 927833887449874460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947140) (lf 8560027915313891016712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566517) (lf 1153055660864077932) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961376916589078724614) (lf 98966986260532) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362477613) (lf 7084360459103108497438) (lf 4362477613) (lf 4362477613)) (node (lf 12617996333166321254422) (lf 1153002877996924942) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3260675)) (node (node (lf 954862087049461892) (lf 6641539514444890226704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957909018) (lf 7822284272944942678060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 130852890460196) (lf 1876163) (lf 1876163)) (lf 3244337)) (node (node (lf 88255274414894044227608610) (lf 954849988058529816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 112713432342661) (lf 9371900864724097204300) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 140749300170800) (lf 7315742763) (lf 7315742763)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 900818886352863256) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 14161330214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497500845) (lf 16376070260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900812293645844612) (lf 94560953065500) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390292645) (lf 1144013269854748700) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 134149546344456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 206715971502168)) (node (node (lf 26939175837705) (lf 954868679756480547) (lf 26939175837705) (lf 26939175837705)) (node (lf 7718002739) (lf 7822320294045380313118) (lf 7718002739) (lf 7718002739)) (node (lf 14564368585) (lf 90169885884436) (lf 14564368585) (lf 14564368585)) (lf 3375377)) (node (node (lf 2080595987) (lf 7822230214356251344912) (lf 2080595987) (lf 2080595987)) (node (lf 8523358271) (lf 864790092823658548) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 127554489745446) (lf 7852564517) (lf 7852564517)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 105561438289944) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 14161576004) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983758) (lf 15838576720) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15944059559947) (lf 10939760668) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819243179) (lf 109959484866588) (lf 12819243179) (lf 12819243179)) (node (lf 5436448785) (lf 8707601870102859120652) (lf 5436448785) (lf 5436448785)) (lf 1711436586065756252)) (node (node (lf 11879456909) (lf 1144030866671910996) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 9371720700947792756776) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056403) (lf 1153025968144105492) (lf 2056403) (lf 2056403)) (lf 3440925)) (node (node (lf 1302559) (lf 7822320286348798918672) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 7822320309438543102010) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 129753781469226) (lf 6912794663) (lf 6912794663)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 837748700024881168) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 864777994168942620) (lf 101716705222793) (lf 101716705222793)) (node (lf 5167996939) (lf 5239505895649074839560) (lf 5167996939) (lf 5167996939)) (node (lf 7852679219) (lf 1153055657777070142) (lf 7852679219) (lf 7852679219))) (node (node (lf 112711552868493) (lf 837761900606865448) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583311) (lf 7379454321087469649950) (lf 16040583311) (lf 16040583311)) (node (lf 134704738771141) (lf 127552744914956) (lf 134704738771141) (lf 134704738771141)) (lf 140204578889919)) (node (node (lf 46731190542357) (lf 756683904920027152) (lf 46731190542357) (lf 46731190542357)) (node (lf 170428463464470) (lf 7822320299542938452008) (lf 170428463464470) (lf 170428463464470)) (node (lf 2097368) (lf 792723699739787300) (lf 2097368) (lf 2097368)) (lf 3211559)) (node (node (lf 303139) (lf 113254932381720) (lf 303139) (lf 303139)) (node (lf 565315) (lf 918839885421969472) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 130853695766576) (lf 7047028777) (lf 7047028777)) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 1144021517400522768) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431499) (lf 810742494416699420) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114897932) (lf 8560036922513145774088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 112434676543674628493180980)) (node (node (lf 113809185431687) (lf 864793393975787578) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288670225) (lf 7822230222052832739358) (lf 3288670225) (lf 3288670225)) (node (lf 1777815) (lf 93468018163726) (lf 1777815) (lf 1777815)) (lf 3350935)) (node (node (lf 2080579607) (lf 711647914283483152) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276699) (lf 9371846803936382615596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892547) (lf 882795692287361060) (lf 1892547) (lf 1892547)) (lf 3277107)) (node (node (lf 99517413531813) (lf 810740295393411096) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 1144030862041382996) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846266603) (lf 1153049059767681072) (lf 16846266603) (lf 16846266603)) (lf 3309923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 92367298560024) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 116010825924622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 12349489202) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605869319544422404) (lf 107214463729688) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 927836086473162780) (lf 1417261) (lf 1417261)) (node (lf 129756131049668) (lf 8560081958509419560968) (lf 129756131049668) (lf 129756131049668)) (lf 134706416484532)) (node (node (lf 113810124955783) (lf 954870335869190202) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686289) (lf 7527109338470707314718) (lf 11879686289) (lf 11879686289)) (node (lf 1630359) (lf 101164599869454) (lf 1630359) (lf 1630359)) (lf 3293449)) (node (node (lf 10671546503) (lf 7379454313390888255504) (lf 10671546503) (lf 10671546503)) (node (lf 855786745484361882) (lf 954857687324721196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 93469628776486) (lf 1990851) (lf 1990851)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 864793387331960856) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 96762593935408) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 130854232637520) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 102258473984028) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 954865381221548060) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813011087502) (lf 8781695088973470040072) (lf 113813011087502) (lf 113813011087502)) (lf 8523833459)) (node (node (lf 10035389090457605750796) (lf 107215269625920) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 837768498751226002) (lf 7822347315643144585246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1007709) (lf 8707655917696434176020) (lf 1007709) (lf 1007709)) (lf 3227925)) (node (node (lf 12550660251) (lf 7527109330774125920272) (lf 12550660251) (lf 12550660251)) (node (lf 8523341855) (lf 7822347327737772490804) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1044926379995037734) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 107212047581200) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 954875276826345496) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 15839420524) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 130857453863016) (lf 7449944113) (lf 7449944113))) (node (node (lf 42334217805837) (lf 878304192522305566) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243151) (lf 1144026463994478620) (lf 12819243151) (lf 12819243151)) (node (lf 680003) (lf 96766418878476) (lf 680003) (lf 680003)) (lf 1720444884832075870)) (node (node (lf 10403094675) (lf 774698303697911824) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 7084387486198430908456) (lf 134702322573461) (lf 134702322573461)) (node (lf 137453047988378) (lf 1153055654958497812) (lf 137453047988378) (lf 137453047988378)) (lf 3408159)) (node (node (lf 10671579287) (lf 954842294161932304) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 7822347331036307374138) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 12349472816) (lf 16577847527) (lf 16577847527)) (lf 3539277))) (node (node (node (lf 11208351879) (lf 900799095143424016) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 86869740339228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 78074452492296) (lf 13758980235) (lf 13758980235)) (node (lf 16577880243) (lf 1099005860212703312) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891648401546) (lf 954857684640227372) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071961176731336846) (lf 7084324430306089467934) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098997070630109332) (lf 1044912086343876620) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1148555360443678910)) (node (node (lf 83418980840616371454885892) (lf 900799095143366672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416614568) (lf 1144006672785571880) (lf 12416614568) (lf 12416614568)) (node (lf 876647) (lf 101166076264484) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 1368227) (lf 774706000279355416) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 954868682440998976) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 1153025970023153712) (lf 128108541542568) (lf 128108541542568)) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 918828887084204056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912860231) (lf 116010826104868) (lf 6912860231) (lf 6912860231)) (node (lf 1941613) (lf 17181327410) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454789) (lf 109964249595928) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 837768490630152220) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131000460) (lf 140749837500424) (lf 129756131000460) (lf 129756131000460)) (lf 17114783975)) (node (node (lf 1187857) (lf 1144021520219095098) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 9371783745845017919518) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973385289) (lf 129751902421006) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 1261056275853262868) (lf 9371702673355143708688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1126002723126591642) (lf 7379535397975390371892) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 8560081975002093977638) (lf 7852597349) (lf 7852597349)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 954865381221548056) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 14161428530) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485263) (lf 140753864425588) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624254603) (lf 105564055535644) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 918839882200645660) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 78074720927756) (lf 44535523156041) (lf 44535523156041)) (lf 17114816747)) (node (node (lf 9731956877) (lf 954875276826345539) (lf 9731956877) (lf 9731956877)) (node (lf 1089973376418857106) (lf 1144001175227432990) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007699) (lf 12349243412) (lf 1007699) (lf 1007699)) (lf 3408153)) (node (node (lf 51129237020685) (lf 9371783738148436525072) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 1144013269855338548) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 792726998274670634) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 734173610343907344) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 116556554731544) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 127557509644368) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315529777) (lf 134156257230956) (lf 7315529777) (lf 7315529777))) (node (node (lf 81000834017453136398098442) (lf 918841536971112478) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11476983951) (lf 116556554731548) (lf 11476983951) (lf 11476983951)) (node (lf 1728659) (lf 1153018271025725452) (lf 1728659) (lf 1728659)) (lf 141304358985975)) (node (node (lf 12013756563) (lf 900799095143333904) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 9371783751342576058408) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 747687703466000420) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 12819095695) (lf 92361661317144) (lf 12819095695) (lf 12819095695)) (node (lf 141300197744817) (lf 1144016568390221882) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 1062950678941237296) (lf 15503777959) (lf 15503777959)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 954842291477176336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 837761893560287260) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 828752500516749320) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389566579) (lf 8781713156148537688168) (lf 8389566579) (lf 8389566579))) (node (node (lf 43432789811215) (lf 954862087988478004) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 7822194193255813709854) (lf 26941055115281) (lf 26941055115281)) (node (lf 729159) (lf 140746884251660) (lf 729159) (lf 729159)) (lf 3195139)) (node (node (lf 116558232961156) (lf 1143993478645252112) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576115755) (lf 7379562415175108132908) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892581) (lf 11006509092) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 29140078370853) (lf 900806791724777496) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 954873080487510088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108407095464) (lf 1062946276331094064) (lf 128108407095464) (lf 128108407095464)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1144008871808172056) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1044951123033391140) (lf 15503794375) (lf 15503794375)) (node (lf 7315497005) (lf 15570763880) (lf 7315497005) (lf 7315497005))) (node (node (lf 756683911430455428) (lf 139651063988248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416805) (lf 927840484519739420) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 127552476479496) (lf 61028197523471) (lf 61028197523471)) (lf 25233883224)) (node (node (lf 26939175854089) (lf 900827140743299136) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959857203) (lf 7822284265248361283614) (lf 3959857203) (lf 3959857203)) (node (lf 5973286937) (lf 140747018469390) (lf 5973286937) (lf 5973286937)) (lf 3244303)) (node (node (lf 1269787) (lf 9371720687753653223440) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 7379562419573154644020) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693637) (lf 1044936279760633894) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 918839882200645656) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 116011228921918) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17114718439) (lf 127556503011396) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624500363) (lf 113262784528412) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 1144019866924613660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 90169349013516) (lf 44535523123217) (lf 44535523123217)) (lf 1144052310303654074)) (node (node (lf 11879456911) (lf 113262784905294) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412501) (lf 7600833269868454576168) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007643) (lf 134150351650836) (lf 1007643) (lf 1007643)) (lf 3522841)) (node (node (lf 1279072873654468620) (lf 7822284257551779889168) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 7822284280641524072506) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 107763548586026) (lf 1892455) (lf 1892455)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 810737552788455440) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 774706000279355420) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 1071984262045827155) (lf 1663051) (lf 1663051)) (node (lf 1657385143260282928) (lf 17181868148) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 112711552835723) (lf 89620801880094) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040419471) (lf 6641584558137745408030) (lf 16040419471) (lf 16040419471)) (node (lf 102762089264516544363790356) (lf 104463000387596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358953151)) (node (node (lf 46731190509587) (lf 79173158895632) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 7822284270745919422504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1040479) (lf 765702101975515172) (lf 1040479) (lf 1040479)) (lf 3309861)) (node (node (lf 1581215) (lf 105557411463192) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 9371846814931498893376) (lf 17248559289) (lf 17248559289)) (node (lf 860261) (lf 11811815472) (lf 860261) (lf 860261)) (lf 3391829))) (node (node (node (lf 40134925950983) (lf 79173159247888) (lf 40134925950983) (lf 40134925950983)) (node (lf 12550774955) (lf 954855485616750620) (lf 12550774955) (lf 12550774955)) (node (lf 100344237589254090412032012) (lf 8781388844198808289288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852564565) (lf 1153055660998295662) (lf 7852564565) (lf 7852564565))) (node (node (lf 9961593089371192508422) (lf 107214464319540) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 7379508364282998194206) (lf 3288702993) (lf 3288702993)) (node (lf 1777875) (lf 90169483231246) (lf 1777875) (lf 1777875)) (lf 3285391)) (node (node (lf 116560313360516) (lf 6862900443329807499280) (lf 116560313360516) (lf 116560313360516)) (node (lf 11585104751532957843482) (lf 864785694777147436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 134151425392676) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 88255274378863047984037892) (lf 86869740339224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 1144026463994871884) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960491) (lf 8707908134668730171440) (lf 7449960491) (lf 7449960491)) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 927840484519739416) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 14161362986) (lf 1646665) (lf 1646665)) (node (lf 130307833233612) (lf 2097336) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 900812294115631238) (lf 94568939094044) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318390292621) (lf 864793387331960860) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 1153025967338799112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315)) (node (node (lf 44531361882121) (lf 954868685058244672) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 900806795214782494) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777865) (lf 93468420816916) (lf 1777865) (lf 1777865)) (lf 3440913)) (node (node (lf 2080595979) (lf 810727106085814288) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956063) (lf 9371810779537410097204) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 1144019866924613656) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 680016) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 15972810832) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944059559941) (lf 13087244316) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879669903) (lf 1144024264971190300) (lf 11879669903) (lf 11879669903)) (node (lf 5436416017) (lf 91268860657676) (lf 5436416017) (lf 5436416017)) (lf 1711436586065690716)) (node (node (lf 11879456905) (lf 139646433460259) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 7084360464600666636328) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728667) (lf 9002893894868871446548) (lf 1728667) (lf 1728667)) (lf 3473693)) (node (node (lf 10551960965571011592206) (lf 7600977371862391160848) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 21475369022) (lf 900822188377571386) (lf 21475369022) (lf 21475369022)) (node (lf 16040927463) (lf 130853293113386) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 878304191582781456) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 900806791724777500) (lf 128105521225897) (lf 128105521225897)) (node (lf 7181295691) (lf 6493884492663606050824) (lf 7181295691) (lf 7181295691)) (node (lf 16577896691) (lf 1044942872669454404) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 864783491727163427) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780697633505422) (lf 7527028273677414498334) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 119311307415701) (lf 129751768203276) (lf 119311307415701) (lf 119311307415701)) (lf 1153061709118619886)) (node (node (lf 46732801155093) (lf 774698303697944592) (lf 46732801155093) (lf 46732801155093)) (node (lf 170427658059798) (lf 9371846801737359360040) (lf 170427658059798) (lf 170427658059798)) (node (lf 843877) (lf 8560081973902582349860) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 319523) (lf 116553869918232) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9371864829330008408128) (lf 581699) (lf 581699)) (node (lf 7047028777) (lf 134152230699056) (lf 7047028777) (lf 7047028777)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 13086457880) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167038635) (lf 837764092583575580) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 8781397851398063046664) (lf 130305886871749) (lf 130305886871749)) (lf 134706483601589)) (node (node (lf 10671497359) (lf 864793387533336634) (lf 10671497359) (lf 10671497359)) (node (lf 4362477585) (lf 810734802667208734) (lf 4362477585) (lf 4362477585)) (node (lf 1728711) (lf 96766553096206) (lf 1728711) (lf 1728711)) (lf 3514795)) (node (node (lf 1677910023) (lf 9371657637358869921808) (lf 1677910023) (lf 1677910023)) (node (lf 105015911211163) (lf 7822338316140471222316) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 1044925280483409956) (lf 1892515) (lf 1892515)) (lf 3309875)) (node (node (lf 95119098552453) (lf 837761893560287256) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311429) (lf 116009617580070) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726091) (lf 8781713125362212110384) (lf 15906726091) (lf 15906726091)) (lf 3342691))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 1144006672784883736) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 14161133582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846250155) (lf 104465550524466) (lf 16846250155) (lf 16846250155))) (node (node (lf 92918464454791) (lf 102265520603160) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131685) (lf 954857684640038940) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 97865662087176) (lf 112713499443340) (lf 112713499443340)) (lf 1103514964915290292)) (node (node (lf 13892706439) (lf 102262903357475) (lf 13892706439) (lf 13892706439)) (node (lf 12953460905) (lf 7600896314765679738910) (lf 12953460905) (lf 12953460905)) (node (lf 2023575) (lf 107761669537806) (lf 2023575) (lf 2023575)) (lf 3326217)) (node (node (lf 86871553228934) (lf 7600815242275805528080) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078634) (lf 9371900847131911159852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 828759099599880230) (lf 1990819) (lf 1990819)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 900822184887795736) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 116010288545840) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307430383788) (lf 17181376592) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9597722763) (lf 102265520603164) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 102262903357468) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855776895118) (lf 1153049057083326472) (lf 130855776895118) (lf 130855776895118)) (lf 8523833451)) (node (node (lf 10035389090457605750792) (lf 954873085252239432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089973376486105250) (lf 927828392979054622) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 761883) (lf 1153018271562596372) (lf 761883) (lf 761883)) (lf 3277077)) (node (node (lf 12550627475) (lf 7600896307069098344464) (lf 12550627475) (lf 12550627475)) (node (lf 12953575611) (lf 927840487606960180) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 8707908129171172032550) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 89619861569552) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 112158508154904) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906121) (lf 15973638254) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449747505) (lf 134155988795496) (lf 7449747505) (lf 7449747505))) (node (node (lf 80999653353768227677749252) (lf 900806791724818462) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583345) (lf 954876376337989660) (lf 16040583345) (lf 16040583345)) (node (lf 1745107) (lf 792710505600253964) (lf 1745107) (lf 1745107)) (lf 1720444884831944766)) (node (node (lf 12013707411) (lf 810727101253746704) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7379535391378320605224) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820749) (lf 6494001601647080685604) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 10671579279) (lf 9371900831738748370960) (lf 10671579279) (lf 10671579279)) (node (lf 12953575609) (lf 927843786141843514) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 855785096081817648) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 900799095143686160) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 1144001175226662940) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893197963) (lf 81372987424776) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 140753058463824) (lf 16846315699) (lf 16846315699))) (node (node (lf 918828891447050372) (lf 1144008871808360492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176328683662) (lf 7379472335485979164702) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9002984002601856041108) (lf 1062926485121794060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249067201)) (node (node (lf 117110136283283) (lf 927820693310242832) (lf 117110136283283) (lf 117110136283283)) (node (lf 12886417576) (lf 7822230229749414133804) (lf 12886417576) (lf 12886417576)) (node (lf 942187) (lf 1044936279626416164) (lf 942187) (lf 942187)) (lf 3195179)) (node (node (lf 1400995) (lf 810734797835190296) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 9371900858127027437632) (lf 46734412161093) (lf 46734412161093)) (node (lf 1049465172316979368) (lf 8560172052492199690288) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 927836086473162776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181895) (lf 14161313828) (lf 5302181895) (lf 5302181895)) (node (lf 8389501035) (lf 12752191550) (lf 8389501035) (lf 8389501035))) (node (node (lf 110510650499205) (lf 113262784528408) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 864790088797028380) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806791) (lf 104462731952136) (lf 61028331806791) (lf 61028331806791)) (lf 139654554599654)) (node (node (lf 9346855575561) (lf 900825483422728227) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390276241) (lf 7379562407478526738462) (lf 97318390276241) (lf 97318390276241)) (node (lf 729173) (lf 134149948997646) (lf 729173) (lf 729173)) (lf 3293453)) (node (node (lf 10330573011789929414664) (lf 7084324422609508073488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 7600896326860307644468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 8707655927592038826022) (lf 7047258181) (lf 7047258181)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 102262903357464) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 1507411) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718443) (lf 129755123646526) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403045515) (lf 107215269134364) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 927847081589604380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465229) (lf 639588118269378572) (lf 5436465229) (lf 5436465229)) (lf 17114816699)) (node (node (lf 97316511015053) (lf 954875284275494988) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 6862963506918730334248) (lf 1482805) (lf 1482805)) (node (lf 679963) (lf 1098979474081218580) (lf 679963) (lf 679963)) (lf 3424537)) (node (node (lf 1279038238836817932) (lf 7379562399781945344016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 7379562422871689527354) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 97867943788586) (lf 16443547813) (lf 16443547813)) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 711647910458277904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716705222821) (lf 1144030862041055256) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262138234951729288) (lf 129749620514896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047094321) (lf 17181802604) (lf 7047094321) (lf 7047094321))) (node (node (lf 81000834017453136398098436) (lf 954852741804097566) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040419495) (lf 1144030862041055260) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 97865930522636) (lf 1744981) (lf 1744981)) (lf 141304358985967)) (node (node (lf 7748434236364146507923) (lf 918813493921251344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 7379562412976084877352) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241755165) (lf 8560036937906308562980) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 855771350710796430) (lf 94560953008152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559295) (lf 7600959383852160712768) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266164902) (lf 1098979475960266800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539279))) (node (node (node (lf 1122313) (lf 954852740864573456) (lf 1122313) (lf 1122313)) (node (lf 10994520700901422022666) (lf 864783491727163420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388872717) (lf 90169080578056) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566565) (lf 1153052362060709992) (lf 8389566565) (lf 8389566565))) (node (node (lf 43432789794827) (lf 954862082686738484) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288703017) (lf 774706005648179230) (lf 3288703017) (lf 3288703017)) (node (lf 729111) (lf 8781713105571002810380) (lf 729111) (lf 729111)) (lf 3227907)) (node (node (lf 116560313360530) (lf 6198817656675055681552) (lf 116560313360530) (lf 116560313360530)) (node (lf 32439015923739) (lf 7527136367765052981292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 127554355527716) (lf 1925349) (lf 1925349)) (lf 3178801)) (node (node (lf 55528357437477) (lf 918821190502694936) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747322053) (lf 9371900862525073948744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 1071953475720052784) (lf 1925227) (lf 1925227)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 837768490630152216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512007) (lf 1062965521542905892) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 15839199340) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 107212987154460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 954862082686615580) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 129751499767816) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 206715971502168)) (node (node (lf 44531361898505) (lf 918839888039215168) (lf 44531361898505) (lf 44531361898505)) (node (lf 3557187603) (lf 864777998195752990) (lf 3557187603) (lf 3557187603)) (node (lf 729113) (lf 1153049057485979662) (lf 729113) (lf 729113)) (lf 3293455)) (node (node (lf 2080612379) (lf 6862999522521609830416) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956091) (lf 7527136372163099492404) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693605) (lf 107763280150566) (lf 7315693605) (lf 7315693605)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 927847081589604376) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485877768) (lf 12348710992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911055) (lf 129755526299716) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 116559171977244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 927851479636181020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465169) (lf 7231862344203410636812) (lf 5436465169) (lf 5436465169)) (lf 14020088513050675347548)) (node (node (lf 9731940489) (lf 116559172304980) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 7822194198753371848744) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 17181081620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375389)) (node (node (lf 10478164980977407000588) (lf 864770301614358544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 864793391358541882) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047274535) (lf 11409162282) (lf 7047274535) (lf 7047274535)) (lf 3457353))) (node (node (node (lf 4764803079) (lf 810727102260609040) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 810734797835190300) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 1099005866588143720) (lf 5302231115) (lf 5302231115)) (node (lf 1657385142991847472) (lf 1098982770468323390) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 95117487743109) (lf 107212987924510) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583335) (lf 6862945487022662680606) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632852) (lf 107761535320076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358887615)) (node (node (lf 15944596496389) (lf 1143993478645219344) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296204436) (lf 864783495753891880) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778271) (lf 828759099465662500) (lf 778271) (lf 778271)) (lf 3326245)) (node (node (lf 1581201) (lf 109955994845208) (lf 1581201) (lf 1581201)) (node (lf 17248559281) (lf 7600977398250670227520) (lf 17248559281) (lf 17248559281)) (node (lf 860233) (lf 127555160834096) (lf 860233) (lf 860233)) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 107212048400400) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611234443) (lf 92367298560028) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 6494001586253917896712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852433461)) (node (node (lf 9731956875) (lf 1144013272338382900) (lf 9731956875) (lf 9731956875)) (node (lf 35737416572945) (lf 7527082316872943042590) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777863) (lf 738668409583337486) (lf 1777863) (lf 1777863)) (lf 3293443)) (node (node (lf 1237015) (lf 7084261372214724771856) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 7822320301741961707564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925351) (lf 17181212708) (lf 1925351) (lf 1925351)) (lf 3195187)) (node (node (lf 88255274414891845003001860) (lf 1144001175226662936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 954876379022393422) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181262891) (lf 8781695110963702595632) (lf 7181262891) (lf 7181262891)) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 954862082686615576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 14161412144) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 104465953325118) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 900812294115631236) (lf 94562496643100) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304007577771) (lf 900822184887795740) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 1044909887320621064) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523849851)) (node (node (lf 44533509398541) (lf 954868679756505152) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816485367955) (lf 7822338308443889827870) (lf 102816485367955) (lf 102816485367955)) (node (lf 778333) (lf 9002776801278559600660) (lf 778333) (lf 778333)) (lf 3457297)) (node (node (lf 3959676955) (lf 9371756716550672252944) (lf 3959676955) (lf 3959676955)) (node (lf 4228341791) (lf 7822320306140008218676) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 130853024677926) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 927851479636181016) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 1728592) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976913) (lf 16375513168) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957921293) (lf 139651063988252) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468651) (lf 927853678659469340) (lf 16040468651) (lf 16040468651)) (node (lf 12396576851988690042896) (lf 8707610877302113878028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14020088513050675347548)) (node (node (lf 792713258540826760) (lf 139651063988348) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025331) (lf 7379508369780556333096) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056395) (lf 1044916484390387732) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 10551960982613777399830) (lf 7822338300747308433424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 7822338323837052616762) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 134151828045866) (lf 16577798375) (lf 16577798375)) (lf 3440973))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 918821190502694940) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214667) (lf 76974940848136) (lf 5302214667) (lf 5302214667)) (node (lf 16846332147) (lf 1153049061109858372) (lf 16846332147) (lf 16846332147))) (node (node (lf 774698310208405636) (lf 864783498371137576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731369638) (lf 7822176178857304195102) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 134704470204565) (lf 130851279847436) (lf 134704470204565) (lf 134704470204565)) (lf 1153061709118619838)) (node (node (lf 46732801187861) (lf 810727101253779472) (lf 46732801187861) (lf 46732801187861)) (node (lf 170428463366166) (lf 7822338313941447966760) (lf 170428463366166) (lf 170428463366166)) (node (lf 876645) (lf 8707655926492527198244) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 352291) (lf 8321728536) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 17181311024) (lf 128108608430249) (lf 128108608430249)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 89620801110040) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550758539) (lf 864785690750451740) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 93467615510536) (lf 112713566560397) (lf 112713566560397)) (lf 134705544077493)) (node (node (lf 13892722831) (lf 878307492936286266) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132547092496) (lf 9371756724247253647390) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023635) (lf 792711605111881742) (lf 2023635) (lf 2023635)) (lf 3547567)) (node (node (lf 204823) (lf 6346436645261274316816) (lf 204823) (lf 204823)) (node (lf 138001528610987) (lf 9371864818334892130348) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 1071946878650286116) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 125905692598437) (lf 864783491727163416) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 14161084424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 9003074054247129382960) (lf 15906726059) (lf 15906726059)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe647a28fa2965f0c4c1ad4ad38a6a3dd2534c66b0d2927e628e855a8f3f1e843cf497f90761f2e40487ca8e8729a43a181d515a6065c0c081d712fe27e45998b2f167214642a88b37166b056c3388f5696671b9c59d8fb716712cbe0c081970aae2ce47e28fb710322cec3a38e7b037a0e441cf80ed165e2cd431c8e98966301f40c847439f761d0c4bf85590a3a2ccc04e89f906ce01f464647439f7629a4598874303a62b4a7ddcb3114d23eec5988a6903a627e44bf817f16723f1440c8fd58f363f4a7e2c517102e1cbc34a818d0cd619c47e284c7166d3f4e17e83c28e87142c0c08e850e8620d4395851913f22cdc7e8c15b03193ede2ab83a51f6d3f062aa8fc09f9f0e4c1de4fcd8a263f2e2eb86989f9301f46494fc78d3e3dd27e2c15102b6139459b4fc382b206ca7e0c3a10d8d3efe2d2820c9f6f1a7c7db8e7a9f7b03fc7524833906a20cc7bb4fbb9e8e2b4a3a6c7a10e991e1e40c87869f7320643974f81906a3e027dbce8f1ee93ed641488270d793ece34f8fac9f631aa47d64faf9e8a06fa7d6c39b1ee73dcc7bb4f419e8220ca7d5c6ad0d56162a7d4c4cb0d5619a27d3c6af07661b927d2c4c709c913861f784e09f4706047b34fa18b3e187a7cfc6110d813e7626384e09f3705fc0c64f99833206ca7cbc18d1f2b06cc7c9c7390e593cf60cb817b1e7a06fa7c8ce930319027e0bd8f66813b0274003809e9f1f1d0c7c6c8351f171e5c1df4f898c5e18d42c54f8782b63d3e2618f4e9f0b1a8c35d4f83862a381a7c0c55510661b1a7bfc82f0fe61cfc0d94f59862a0e1a7abc51109863d5a3c5c7a10f151f567ac87d49efb20d44194f7b821e06c27bcc69f1eef15541cd86c69eeb15541d286c69ec33d8439f4f73906620d47b8c79707793dbe0cf86a31edb155c0c08315073e0dcc3c788290e8a06fa7b5c41308a13da641488269ecf155c1ca819f037d3d9641587d709ad3d8e3ed8f618fe620bc35d4f5f88723d763ea8f5b90521eca3ebc8190fad3d6641488369eaf135c0c68f558faa20a43964f538aaa1a7c79f8827105220dc3634f5187621b7a7a7c4d70fae20647a6c73b03653d2e2de86dc9e9319ac35d474b8fe61d2a39cc8290e711a8635086bc9e8f0e647428f45877a3d0e3a18f41906a1e5a79fc69f0d753cf60d98743106a1cda0fac03903e93cee1f784e29e73145c0c8475981061d6441087009e6f17342e5850880d707942e6806a9e6b2074799c7f30e653cc605580de8e6b1cd43a74f2f8b5a137c3444f2d8b863c2a795c59f0c413ca609780de81d317fc05582a5050502ce059854481cb039400480e89e4f167c2e182470bc93b6e0f48eda9e4b16b434147678bea3c820f9c05903b61d9c10b855d0aca07cc78d8f208ecf076c3ac875b1042208c3a7876703e6157c7904f2380c6142275fc4f709f23afa76dc147068a3b6a790c0a504e13c7e2e0844a9e3b0f6c23883ec88ff151473c847f01cd3c6e3b2874e8f571fc43d54f1981ce3c5e24085449e2b051c021816a9e270a741414f11882e008a787c3db09a20faa65bc1e9196d3c360508111018d3c2e2cf85e49e1316842f2406b80d6087a783c5f90c3d3c160d481a700453c0e1d383848e17208c38546eb8dd60012780c11105fd3bfe0d383888ddb1bb40024efd8b56187a203c3df0906101a77dc3db0b3213441f6477588fa151239ac8210ee91bfe37f87349df314fc2444ef780ce142277ac3df080d3bce03585089de320843ac47fd83c601342d882108ebb16f42f246f18de21d7237dc56b0df61ff2777c61d1ddb17ec2fe85449dd719843414ee98eb6208c3b3477b8bfe187a37ac6f50ef53b9e3b287089dcb0f7c02685b108053b8e1ef804d0b6210123b2c8210ec93b862ff86208eef1d6c41187769dbf014410f470f8fe21c3a76ec70d0f4f20443d34edb8cc20caa76cc1e3009a16c4107475390221d4a76bc597006a07e23fbc609016a0a0a313c6f10fee15aa311c6230ade189a76ac1df00b2085a769c8350e853b462de85e29d9f168c2f14ecd89e61d1c40c87e29ce739cc7384ecb8972175c7304e7580aa16dc10b4e739ce618f473a4ec984d2098c2d285e29d8f02d42a24ec58cc216843404ec381621512760c6990782205c40c879a9d7f156436e853f09453af62eb85d915b53aee40d8eb990121eda75bc5d713d917b62eb8af48bd717b42b685ea9d6b131c28c850898e708ac1118c729d6702ac14e80de8883110421d85089c533acc327864d1c513ace6e586491b993ac6300863a9d5f0e34229c6b30d62162a0d1ce8d039e068c011444d88a613dc22646018c0618042a24ead90521f52755c1a3016d3aa62a584d51d4f06c43e6c7d710321cea23ac45708e91b6e28486db0a891bf637e87cc9d4b104c751c46109493a8613a830105c53a7e13a838a9d3b104c2544e9b8826129274cc6af0dc13a5e16a838a9d2b0644749c743106a1caa748c6c71d1f1d2c3f9883c870f06641b94385870e150c1c24e8d830606840e74e8b83fe17841324e898b42178a743c2fd097603040924e858aae065c73e4e83862a0d6a740c315067139fe28b86949cfb0e6473d451f8c8618fc72144eb898613ac28f84d69cf706040df4e79815202b42a24cb7828e0ca2638c1db03e93186638803100563182638ccb7004e31c273bc04301c1) (ReplayFast.packedGroup 6 0x14c435e4ed79eaa1352754c1bd036203ac05c8e75861204fa639c6ed0e0517762ee8a7e906b104c2244829807a0104271482380c21422410c15109cd20661f784e1091a121c2d384630c3d205e257861108e6125c3e387ba902311347b583e507de41da404c55320f11ffe2ab8f3c8ff7079476f47f989863aa20fac59d03e91fd60f38f128fe7077479047f18b2a3c723f7c22918e51fb61168e748f43076c76b41c18aae070218ec1e10639085e0ee821684e3077c138426f83be09ba139c1df04e50fa61ed83e887d70f6c1f543ed87b60fb226cc4c309b107e60ed81f88933154c24c44d78986135a269c4c309a51b1e2aa86c6837b155c0de41c38aae070a362c5550d891b2e2aa86ca893f154c24f449d8aa6127224bc553092d126e2a9849a83ef076c0fb41f183b607c23b1c7a10ec51f9e3f987e68f5f1fcc3d7473f8fe61cfa377c8110ddd1c9640887248ddb208c37647a590461e923a8c8230ea11f0640487c08e3f202438f476190121d823f0c8190fc11f9640c88168fc720a43f147bd90521ef23bfc8290efd1f4641a87e48f1b20d43c647958f2a1f423d6c7950f5910463f884108e2f1fc438b47058fe21c12393c7ff0e4d1fae41087ea8dd72084375471190421c422b5c7f90ad51fae3fa856a8fd31fec2b545378fde14da3f3c7ed0a6d1f963f485368fc71fac29b44f38fca13ca3f0c7e309e51ebe3f384f28df31f8427944118f5e1042002c6f900091bce37980048ddf1bbc0024ffb8d52067c7fd507f830206fe2ab81bea0fb006419544e18a361382364c5550d9139f62ab8e7c9df700dc77d476783be1d9a109c1e3042508460f1821087ff0f7c1ff440587be1012334c4cb0cd1053e266814e841b078c106420f83c6083a105c1e30415087e0f2821e89d3131c27444e3898e138a273c4c709cd11a61f1846888030f7c200440387be100a20dc3e108350a0e0f38282865707a4195432d83d20cb2194c1e906510c960f48324864f07a41934fa98d163ea2074c1e701d11fde0f387f6a0f701042435079837a14cc24c507796de2dc4308845708e541d62308488a0e72ce434a50718b421a04837c5790bc941b60bf835e9e971a347a5506b88261422834c3371ac5419e3c78744a0cb0f94225502d887e142279dc6791e753d3e3088f4e9f3f15447cc47b78cf21eda7cbc1971f6d1ed681687b49ecb20bc3e1c7f30f853cee26185511e753d6e3ed882e9ea33d6c3de4f4f8c52194279dc6bb02be3d92413c6af1ea117765ba87431412209c2ee851916e517762ee851d16d917762ee9062904f282428b874316ea1764832906316e6131c2728ae503a6263c18882fb00f63d3c79d84e102a219ac0c48f350d3513968318b73098e145c2a8819702f61ccc33584e502a23e5a399d06316e6131c28b85510d36205440e88290fe6209c399818d02a23cec7cf8b6ea0cb1d0c2ec8b7514122db48318b73086b020421a50638a2e19c47e28fa39f461a5a7e2c5170aa23f12830c44d089616842e085e49e9f263c5ba8b6f0c46039430880c119951ede2a88f4e886b131c28b85dd20be1a64278881b103a20243f987b70e6610d40c483e502a2138a82fc5170102177482ecf8d0321416e2308484a0b31a7c2a886730d2a205482bc829104e1aea82ac8150d21414e2ec90518a2e1a62827c55702f606fa826c54b02b63e627dfc1e31f7d412e0a88fa4a0930be428b901720093b061ca8faf09de3b02823c8190f691d063d08740a08b152c0ad81891f263e62821c1971cf53e0634c8f8110251de640887789f831aa47e050418d520e847ac503f817211e281ec0d90045135626184d4a0770564807d00f0785401e0c8872fa00e1cba81cc1590a9619dc7ab503782b63d5a7c7c5571f1d40d640c88170d3140ce39c87989f1b3e3439950038a96400a818c40b086d3fb62a78feca05f196440b902d90322012815c3e7085d40a60af81b29e9f057c7a750278f0e0d7a37bc0050fe21bda812c17b0319408e0d484650a89408605c813ea03f01ec0c84e7b8aae0e9473d501d9d721cc280dc51720331a6480bc817200f206480347db8fe61f6a390c7a10e4131f67dc871c98eb329463a822718f91f1e41a87c6a02b16f431d41938076037a0c4c19309de0622809c5350a4a06ca808c3350365403e0c6900d9f721e6a805c4c30a1e057c33b854b09ad138626384e0824b03042588124a013131c79d48079012201a803c79b07853e363f9881d0d311e0e7c687829fa314447e850058bb21a62801c15b03653ebe2ab8faea0033cfc7f0c6951ecf3f844134f43872a05ec1de8f431ecd3ffe1de8fdb1ffb3da43cc4fc38aa205647e18f9303193fee1d18e918aaa3a427fcc1590ce63f9e28b8fe69fef145c2a884c302b619c426b8ff59f461a527e2c4c302b63f127f9c16902ce008a7f8c5d7086d3fbe0cc8fc29fdb03040d84feb88c215127f4c5d7085d3f9e0c68fe59e6a1a527f1c15f0a9619dc7a74fe1905220527efc73f0fe620ba7eec54b02b605ec7ab4fdb8d463f6633986ba9d233a440df4fd789863f1633884d69f0f154428b86711f0d3e3e7c781be9e833d041df4fbb82a206ca7d1cead10293d163518f628f0b0d6c1b987850f1f20a43c74c8d906a1e0a59dc62f166d2ce67be88128fbf20d43ef84f2966f1a2c346858a9667)) (q (ReplayFast.packedGroup 6 0x7540eb8b8113ca065c4a28a131f6e28543738a0d13f2282c25e85570302130c28786710bae1a444098ed30f8e1f7c0de8809081203ac7518a0e941b25145098623217628325c0c15b03aa075c8b68ea71702424686e8e9320853a9e8418aee970314440cb817b1d4e2e2486e872b1e663b4c40e81bd0d3203ac07685d7170218e474e8b789d4f05ec0cb8ea71f8a20440879090a2db420c4c94005818202ec1f487ad000945ae02280dea2ab0d848aa40718df601c40024efd8bfe3bf28b4c3210b1545161b091450321459e646872aa2cb010477a516387c615128b0c6730d29107e20f8696824f01fc093515f8cbe19841c4515d9d1e1b22825c4e5150e07540eb8a890a92273c2888a5512ba19c48ad806f00fa2a0428e904aa2b719c48325159875a18e437151578a0e073a8aad0050e8508de2ec82fb00f608da8a9c7890f0e1d2c569c83915a545460228212a29f022c0488022a29b177c2f0858aa297086413151498fca39fa8a3c5f90b15451603d8742a28717841f88448a2831abc1c4513f8402013a89ec6050b1543a607690e9093544d60de8535226944ee140838a824703b4091513981da06f289bc30707b144d67b485490d7544ce3d383e8a2631844541512f8b86001c10f512d8ce639fa3abc1f90c671eb43ab462d8c6618b42c5512b8b52100a894c197037d449e20d8508a24b06047fd5123904a1ada3ecc54708ea1f6426947c38f8620f27d1cfa309a544867d184d6a23f1a1488ec6792237057c69a47af8f5e2072877d0ef0379446606084bb19b1445e20c81071d450496092864108f144563398e54a227168474491118af21a0a887c74d103d443632f8682a217029c06f51098fca1a52883c6af0dc944162818450a207104c25150878e723da484351019f4a19ac34850ff8a6211e287ec4570fa143ee2a08488a1f3011c2d68404a1ef10142d484888207073c080c1010206008a404c40b101143d63f2869080db086403650f38fca1cca878c5b11de93b161a78ec506ad43be2788498a1db0e7c0cf907ea1d718ac24e849b09e243a629981bca1cf17e431050e580be0992871c07d02fe2042870c07d15c9437e28184aaa1bb05fc7e84f5f87ce151c7af84d4a1b7011c201498f931e20ea86cc49712fe1b1286bc17b01da062c7dc9094a1ab029c07150d3881603b486990948df31be426b50d3a08e10da868c4790a621ada867c54902ba19e426b50cd8082025a865c0b9091529a65348fa4a19311e43e0873ca18f01f428a840b0bae10dc3dc86ff15c9431602d8096a1871a7c85b480981da202285dc0e50c2242ea860c097217f004c0b550bd8d5e1b7a85dc0c119e142e63e58748a16f18ac36250b58ba2113a859c04100761232858c485091a1194857c04301bd42b624b90ab8a621b12854c27f0715429e3958e7b9da63df4569cad31cf5429633b815d1fcd2db628c855a94ff145c82c4a098d3e15443388f631f89263e3e5849a90331a7c36244e589ca263c5048a7f10322db4851c07d214314542eb8b759f1a2b925b9c1a5039d2dbe01e809694ff263c5b784bb2141206628e8a7f16ea139450489f90dd23fdc5b984c71032402427083ef0086037c00c84651cf205ac24286ad0cfe187a850ca7f16ea263c5b780e50c4603043088ce6a13f00640b5509d8076121a84dc5a11d1242662bc8680a12f18e425350958e8e1f24404506595ca3cd473f504b8a22130c0bd85571cfe204c40a87df1d5a102483284d29eeb0e9484a8f749e3b1aa436346018cd6412a250c601094211a25b8c465090d2b960bf81908e6719c478e469b8b4e187a2eec4630a89139634d873316de12e45b684af16e2177428e80931ed617440e98ae514fe28242728b74a12b20f43a581c2a12342443e947338e662dc42309095025a3a8c25384f70ab618e4374509588c2122424385a90c3e17e473ac0ff094d1cce0e98ae514fe065c504817b0d3612cc5b687331cea03ac0de87451d5a4252399c5dd012614740e98ae514fe065c504817b01721ccc5ba4ea98cd63f9a399cea716e613841f7866b1d521cca753c55102b63a9c7e24e758d3612cc5b685dd012639d284acb7510323f145b9509382f6065c0de50919da606f2847cf7d0d891f663e087d8a11b323474146fd892e194437e880a9fe3102c7f8508b8306008a844c69f0d8d421e80986ba8cab184432a50858b5a100a344c46109451a1634485710d09420e28890818ce2152483ccff509ad41de28884c30ce2152473f8813102a1f7c756842109a53d760c1814e88633d742184ed78a9e056c7e883e71dad3f2e37b87e89e9f1f948284ea98ba2175c2268b6c989f15447c248118a2e056c7e286f99eaa062a34dca090df2145c0e98ae502f60644799881d0bba1a6c0498fcb16d91be6037869b9412074c572817b14fe065c5ba85510a2e177434d8151031a1cac3968ed30e723aa234dca0903a62b940bd8a7f032e2dd483b8b730a32145c2718fa507ca19ac37c8b6d0bae1a6c409881b1da63ae440381bd085e03ac204840b16e23a8c2548f4f16dd1be65ba8a7f1412145c0e98ae502f6155c83b8b730a32154427290090ba22dbc311881108a218443de8409189e1be283bc55102b619c47ab817b03a62b9279ec6eb0e453c8602685b104253c762eb869a9e27115c24b4edf88e6) (ReplayFast.packedGroup 6 0xa4c6eb4ccf9ac236bc1468ccea427484c6bb522f9ada0a3466c522d86ae051c1965207a45a481c661828f1969481e1489206a45b33746b8828d1b7548ae1488e3aa453002400c816ca44f001c009816ca26f0d8489b5225844e08ac6ac5223803a003c0735221802a005c59b521f9ba235a414a8e2ea43b00fc90dc5ab041d48661b0830d07b1485e87688d0a42b0db46e0521399c60a346e052118bae3922907c3591a9548362d7820ca417482c06280bf1349482e4b080c3154148266b68cd905263752903c2991aa54816022820aa407063c1b2520186da33528ffd1e506c947f673c90ae9a8f08b46a351fb9cf246fc06f41b98b5608320d7c1af0a4e06e28fcc5bf0d1d47de37086e30d1a3eaa8fac04723e7029c07051f1815603828f7c04909d147b6024804d09c547ae2ba800d0b0e05ac3418fa4a3b71f947dc91daa013146c270900922e719ac0a89172a3d307740f0835c8a5714ac24b51e78e4e05928f2c18f23c70f545b651e183d2079c1c288e889331d243e587470aae126280ec5170bae01f40c8901d08711266076840b0fc214ac24c51df8a2e06328edc51723b639fa8eec7e51f99476e300818c8f87115c31584790f861b128e9c51923a2198465b91d2a3b3169c34151d78a32473e7ce91cf1f4947567c98f9ea3a71a0c2d684e2a3a33e947ce8147239f012c0b54a698a2e43b40cf874708421f940a88a68a2bb0e948ae9042a39b1a7c59cc69516721b120c2ce8d030a073c0d18541083212920c2c505030a12948e5c4670045472625484a70a0a15040e751c78a3640228e2c51b08a1470e31981f6a38315dc2f151bf8086011c27151bd8b3e099a8ddc21905b9461659b86e2967703dc07c80228fd7023404380228d4301148c244598dbe2cec370441188e60fac3d186a10fd5015e295845708b21f7c3f48057082146e62b88326a36f14fc24251b589f6141422751b187d21e9438951af883203ec252519b80160ca28b8c1811f821e2c8b8519185aa073a8c7cfc11655463631983e89ebb06847ae516f850e370a89ac6951ece1b02002c0bd00091e06805815f0f01446e18a8a2e9a4f00ec070418fa31e0d841e883c707aa0754693818f226a1a148c689f322de446a8c6c51702fe3d8c0ac872d1d5a402c8cd8b28a26b075c0cb91350d0a060488a918d0a2e3d8c7e1872b0e5a3b4c75681bd201627145e480ed1d3218e45fb518da2de395289ad135032e46341d290430e8e1d343f2883f22de1b248d78692a31b293c8adc50f1fc544d60c081970a2e3d8c0ac8fc308421cb41d28ead20162fea88ad18d232243b20c7cd2706c20f540ea8685222a29944ef8acd0aae145c0bf867702ba063c4fc8aba9a4f0d841e883d503ae075469389d114ae05fc4af8a970a2e1a1454c867122b6380c73f8115102620547699134a28b09d41c24d2786c20f441e383d503ae07546938a1f13ce251c261850f0aae065c0c091b1236e1d143a387e1236a3a6450b9145144146d68da840b13f2286a8dbc18121da06f450b80ed1d3246d631c8a1ca36714fc37051b18a1e288c1d290430e8e1d343f2883f14461a6436491af8c8a37928d5c62b0d91349e1b083c707aa07540bf8d2715f6075c4cd91ab0e8e3ee487089f9173d46b61c281a7065146ae0cb904321da06f45d58b9101da3a6431c8ba49a4f056c2a583610a2e07540c68f570e561cb43388ed30e722bf41b0918f07a20f540eb8197037a06c44ce81111a4d46a63338328a117061484551a782b614448d2c1970841468e0af91a18a96467e33b9078a08341043c788371f8141e62879078a33b143c2898a40a33719cc69a47af8f5e1a62825c51720953fd63388ff4a06f152c0bf9036a333065c82751978c22464a8cac0c10a9e06d28c9c6a30d79438628b90e09feb3fd4269518d830246325c3c15d170d46463a58788a31f0d840b7518d873e3a0a3f3c7e7105d435e20590d6a3171ab437250cf8ea61c327a2c5110a9219e47a290ce9d03185c35e47818f023a027f0c6731fc113ae275918d231636aa8c6c2870526330a8c5c28d198913ae6ac84eb1aa53e4614382951b751a5e1478dd889d70a2465a44d98286061a212c049083f16bc109418f8986107c3e987dd1d5a1f7c37f8815031e109434b442182f63e44827441f898613ac26c8421031e1cac37f87df103e107a210c42108561f7c4098696a1af01f486b51898b8216fc28451878b5e1a1a8c2c5ab055a084a8c1c17f1d05460659483a517f545fe1f384d4a2fb3d6c79f517b8cee2672839c69f20e61b1a5c3c549170d45e61d38e9ea2ef09d41574d1181da34428bac30d056d09f613e858a8f171e2c41f50818a1e42028b9c17f1fcd1e063ed8780a2e30e84741516f8cee19cc526516d9cfe459659c8fc09fc33f847ed5155a28a2054505c671141545167b48671189d42ee0cc85510369412e7dc8ae49ef745942244f6382b2063279acf95031505d67e2869f0ce23d8a0b7c175001605ba753c1091d492e1e0bf86791ead283e33886ba8d23412c272869103aa2bb40cb8b85141e3edc5c34b819ed21d12507cb851422075457681d713221b9c28b817b032e3f0c5b38e1d0a2e455479a91448d231394348904a941b05ec0cb851102b6152c37c84d70fa61f7476987411ef606f2505c50f0d2920267ca90dc8d23))) (q (q (ReplayFast.packedGroup 6 0x15d42be85e4a6bf0b2c1324a03940601fc4a950f1809a43c29aec56f0aee17929adc34726b301241085357a2a60e941ad53558d2a204c971ced31efa4b8a9a9c5d900f641729a8c049262d48b69168350a69f15bc2b886b48657051c195534da1ca022c135534b8cba1a0c2b6868ea10b14647d29085256d4d2630a82f50186332a9a3c5ff0505148e0f181e7055d11ee135914d268511de23b852308f54d1607c821905c1443e73f910f21d94d0e13582630b863a229a0c07b0bb22dd2250c4a1105945d60fd9174967f176459f533f828e0cf4194533d828e0e227ebc50f1fad38ae2cf93371e1537366e68e2b0c8e388a99dc5a90bfa187299cc5ff0c394cde2bb861ca66b086413353338ade15fc3415331a6364762997c65f0d6a15bc886529b874a4a6a996c05b01294cae1568622a65315bc2bf8680a52716bc1539292a64f011c77a532582f644e2991c2ab0c454c863fb80ab0a8a1ab4141531f8cc24bfa98ec5a70b5213a298dc5710afe187298cc41708a14c5e2d58212a62b06047f3531384f60e2a988c5af042145268a4882aa61f169c340456b86b60d7c18e85bb0ad52b4e3a38ad2a61b1f943c38e7f06b619ac1898352a6170eb4718530984ea0b7a983c3a91d314c1615880e2a1cb439413553038d0a34ba8f3d2ab03f6439687280969e3b0e8c78e46f3a3ce1bca980c3a921794aee95d87eea5ff16bc341518ba48e462c30e4ec78d5e3b1c1c552fd86060f6297dc51703221a6403785d104d14be61018356a5ef3d9c34952f5900e1e72979c17b1ff526162eb85d913092c361cd839316194bc61de8faf0f3214d47b48fd89ed714747b54ec1833e3b02977d02f0d3131f663e8128a5db0be41798742a5cb0e747b88ed31efa4b92975c2f107854ba635e90ff8a4a43fa973c6110d714b961ce92e38d8e14d482752e1872e4ace7a092b2a0bb145c82e52df9ece1ada96ed2dd0ce619c45cc52dd973619dc5f252db9c5e36ec1b68e08a5b30f842648508a5af034406b8022a5ab143c7d145e98ade15dc2f452d39ba637742688d20a5a3114422592cf8b463bd2966c05b0076026245bc8b71172008a635c5d718d515ae37a856a9ebf12e42eb8f5e9ea719cc7a952cb86ae0d3c330832ca1b31aa431590d8a5930bcc1dd46fd8c22175c25c845708161bf2963cf5b09a54b1607f92c38c7212a291fc5551efa1f7c29686c6a2ff151c8bf4a018bb2175c5004e299c5248fa8cbc54d232d3db60cf8f6c9ec705fc7b152c18a2e407a832c51720c92dd628b8b749eeb06047ba4f5f8a1a3d7a956c5ff25594aae1b092aaa503079494052bf8b421d7295ec03d01291a5e143869695cb145c57252bb8b7a3c2a95cc05d09b148f6055923ca33b145c8ce41f583b607d23f8c0330fe14ade28c84e2884b0d3421252b38d520e5c36352a186423ea259ac55116691ede28787b6a39712a425384192395128640386588163151405884a0902f115c2a6881691eb4a841ab47b78f6e14d479d48f1a56623c433888f4a56b15ec2b985e4a56719dc339893891c7184430988e2a56320dc7b486b68f8712bc3e1522f8a323e728b7c3e307c203fc2524d5187be0f8c2424c7b87be0f842bd85730a3a112422580930bc931d663d8c75045a08cc6a84e639eb61ae26d4c6b50a89360e354869f1215353e7308deb0c82398a652c251041d32162eb888c98f732946d482251b051fbe6348c850fde353c1178c7a9b1b48bc6db437d86fa15126aed16f1ac132166348c851aba08946c652af84a64a52956c29f0c414aae0fd830d04d51fd614a828f053237146d88cd101561fd23dac4b320621ed432c52a9a48e18742fd86dc8cab12ec32a52a7817e030457446c184ea081c15746b98d7214943604a69873e29a28b2c51722ca1a62952c51702fe1a64409835d991a0d72951c3570b4e4a861a786610d014a7e19e8388880f011c2d48406a53b021c8a5529b873e26b294cc34107111fb60ee87ec8e6b1cd418e528ba5160e2294bc05f0129486e022921aa52b1694949c045041d4a4632d831c8e4b1c943b4528f833e413a946c5a504b249de01f820e849b093493b528b85760e32944c0830e0a1d52943c39914a949c613c8277250249c410f528584ee008a941c5c9043d4a062bd821d004549fe2e1821ea4fb017c02d82e0a4f7170c2f2527983323e1a937c97d072a26b2935d26f24d62c6278dcf1b03f149de2e1927580be087a939c5f304e141760bd905c9d1f3a3c36550cf8ee61d4c92940c7a19e031a938c0170b1549be1d283a1160149b602a925ca4d70e7c5dc5269814a09c2933c5f504e1499608680e0a4c7016492e526180b2085a92fc5f90c7549762dc8216a4b718642c55259814e042a92bc0590b6e085a92ac05b0215494e01881f0a4a33c6c1384c81846208cc640524f80660fa476e80c8a49b00c4638524b8f5a1c1a924c5791d1147ce01d812b23e5491e2fc861ca48b11142d180410809048e2588122a48705140578022a48333146ac82991bb148fe7118dc90c96388291ec2a1008a039a91dc5d7116148e61968354a46f0f8c1ef84869a8f07540d54c77883a178a00dc00d0036037a635c5d914e12cfe2eb8b3e98d331ac118822b046a31a2635cc6b0466089c63b4c6b9a8e31aa91ac00b01c148ce6dc8d6f050e375a918cd6f19b6) (ReplayFast.packedGroup 6 0x51ce223809ca8e305040b1546f814a1d9c07a87170ed9000e10b800304e151b68fa91f3089547261da863902124722598c515166150763e38ed3032e5072393c1630e4e0fb2a35cd771a6e0cc470640e3803a003c0714cb7868a32da925c145035544862879120a3232b843088adc9e933d249c64e998766069485e8e990a0e4642207d24b07d11036206840ea8d300fca33c5a5042137cea338dfb0c8637caa33c6470c8a399a9acc34d26b151960298027021e020a3f6c58f0fda4e8e1f487a50eb542ae7f9938c9e7b42ac79e529f8766069435793a29f4f13bc27884369d2f06943578e971f4d4a6694c929f04c94f1628d93c4a8c7181c14154618ce24d52a2fc5510e723da47cf944d1f09517639b882528b73e7c627944d82a2500a988c5ff0bf60e2a920c349262147fe6ab8d6704563522855d0ab24820a4c66e50ab85320a546624f3d9ae25134920497f9e6e449a3e7c1590ffd058679e8160893f05140b5449ba3fe0d8a0e1d0ab093507060e181c109e214cc29a849f12fe1b2a092c457096203b42a780c1032e06f43e787450e921ef438f8124a8b31e7c7e7533b8c562ee224ec7c71da61272901d20306c52c361cc8b0ca59b11f499d517f8a1a45fa294c12b2599015e2948056a203144c880527183ca49c28fdc4c723f5407625e901ca1e71434879507782fe41da24cc4b509313b5e2888ed68df3144437c53eda7da121a86fd0df0dc5515e231860a9e3b3df478e545583023a423e7c0ed0f9e126aa29c639289d51460c39126a89f0ec48835057a0ae1e62a26c2971969512e4c4807d16b5512613a83050565511e34f86bc995f32bc08d8cfea88b13342658328a88718e4a19544184fe02da94ec30925394be61b092f8a87f18a4a0f543d8b8a1a3aa1dc69d0d6d50e61cc83c0a86f119405b51638992458a9dfc60d277d50d62eb8650837f4eb40df543381fe129e23084a6a86305ec8ef47a9872a3eba393c7270f5150be26684cb065950b6351942b8c261af2877c7c71da614d429890eea8530fec27150eb81da43aaa13c09d0bd61fbaa12d1c709c2508e0a88ea8a1d30f5c135449d81da43a4278849ca843184c32cc2f50cb1507e2309102a83b115c07690ee993f327c6be82251b4942a678290a90045506e3158aaea833056c26b503982f640e2a0bc00d003e05aa7c6c5170bb23e347e85415a3b62b4aa09ce7901cd50461cf8bb4a81f3e94274851b1dc9103e2078fcaa81b16a477a4173809205caa05cef1042d3a8607586291d41502613a82dca2ef0c148bb54079f763e92a02c5251ee5500e335938ca803054421053ff832e056421053fd8a9e06ca9fdc205055d4fe6114926ca7ef104c9624ebb83d2079c1c2442f885e3aec7e653f58b4617929f9c2e300cb019410f53f18b52169c7ce53ef808605b23e7c7cf0e9a06f29f6c5a90c3d1ebe28b87aea7d707ec13a82b0a7d33f7c35e53e7a5ae0aba9f2c5770c3d1f5684487d51fad4f8e2c1861ea7c30fec2434e9582f63a540de53df87de121a791c0671e45419e8338374a7bb016c01153db8ce23e8a9ecc50f1ecf152433886951ece3e12819c3bf206606d23fcc1970ff14f5e7d88a2ea1ef43dc24353d58a9e03140da53d38cfe0fe427453d18b2207e29e7d125177d4f361f285d125a915861d89144863b0c742b081f8a79702fc0da53c985e60f0a9e3c6130d714dde8df80e088e711cc9bb86b6a78b0fdc41491bf23da013a9e1c50f0ce244d29e0c39907794ba63088551018212ec0da873d8e7a1d043e0883125d14efe34e86bc9faf15247eb53bd81b612329ddc3ef0a363c44044844aa7731a4c7b386b8a76f15247c251eb803e47aa9dac3f9245d4ece140860aa21b1a1429f910d07f2169c24253b18f361f9434953af84ba17aa51fc3991f5d25464a884b7097a28fa4a8c94d09662542978c6b90786192c3494faf8ce60ef43cd87e5275a4bc42938faea75b13bc34a4f2589c63c947d253ab82f606f276fc54d1dbd4ea67ef81b4a21313bc88452f59d0a47743a350c9818243248ca480d9f2a477a329d2f50ca51c86390880ca74f17642eb8b4ea74b0f9c9d24fa38a8e0f9c2eb8fa2a74b143c2a384d2a7474e6c2a24ec185f217647604fa38a263e8a740c54d1d014e86884879aa73f1bc4386502b897240aa81fc2b1055e183481f539d8bb21a4a9cdc6af1d8e0e2c9ccc60908d14e5e2588474a72b0e7484452c7a58e1ae24c7c62b131d4e4e5c090eca723175c828538f9b8a0a746d8538d8a323e929c5c51d0826112a9c4c1fb06cd4e1e10382b0a70b042c16e4f1187c23c429c1c77715a543463de8f6921a14e060a892b6a10b14648df9084a5eb4bd41e14f7b882614747bd8f6aa6ff16a42cf844886d309741b4537d8e161c0a9bdc79b07814de62eb8658a6ab145c1ce93548fc71f8c3a2537787ca19ac9175375850e35da9b9c59f0bc54dc63cd87778fca3ee43c390511cfe477c79c835b06be196c0a087768eb31fb402a87588eef0c743bb87ec9f6b1e6429a8fb4a6df0e448a2536d8dee1d7a0c6c5170f2e1e6c64687e51f720d6c73f833503194dae13682aea06b194481a8804a22315b488853699ac638141988d2ca6cf15cc2c28682a66f15b499b53658af6161434792d89b5316142c083e31b514d8e2b9857b0bc54d868c485e28afb)) (q (ReplayFast.packedGroup 6 0x13945448fd5142605fc7dc8b311fa22de45c2851d23b54296a518b8914262bbc8528519270705eca0a50a594262bbc0bd8b85214a1a440bd836b073a4e0a74bce9716e546ae7be91aaa94b06eca51d49f09ca1a44a50c6e716d9527e1dc81d8824712c409141c38fce465a0e0c62b038603b40e0548f97460f02058c0b1220d10c62a58515086213525b3cb67291d126624c87e10a5e44e2989c15d20493fb60cb93131fd95246a488a88a93b05ec76b441fa3da107a869c49f0012492a779c07d21a525fe779897ea92f410ca4b8744996f198465b4f939f26062a860c03d2181526e0538e768f0319dc3c0549982fe413496ccf931fa1365600b8021030e4b626c3cd950462361aa4bc739232952560cf8420a91f523c53d501f82fe407aa49c74b21d92d9e0ac815b16cd3e0e1c98f829f87065c0bd8fc2a923284c577942b1709523e0ae8159150d3b5602c8ed501e61c5c3af447f808e11faa46c5a321b5522e0ef80a500a61baaa44c36b06593c3e01b8f0ea90f017404a529182824a42794c0a71e51329601f8ca4a90b0d2412781b8a8ff51fc06180c5128151fe4a780bf13b14efe1428622a6e315fc3124fa7850a03925fac41d012d2e8e0c69370938327045fa4b23877a2b163cd8fb91f3529263cd90471f723e9c598418d82fe06324e0cac5149215444e08ba3290a056439c8f6920263f624e0d47f1646074c4e0855102fe2cd45f98519290e476c5b0879b10563f3c1de83c325d62f0c1c882e916fe069413a93eb277e0e2aa43c2f700f60f0c3cd87e51f724b040c4944d2759521639688150ce64eb4524948382b2477aa40cc8d0fca4eb41af547f9e8e2b12a3dc17f23b51d2618082ae83871d3441f87490f9603b431581c28c6716741f580778c6607d2038c07700e147be02691eea8570e648d3541da1161422839c50f0ce241ca363d0130d8d506609682e289ab056c26a53e58dde1c540794f659eca1af2740d3d50a6a3a028d9c54b283140360ac900d035e1cec39c8fb90f32062409083c2a01b047c08e83c3201a062286fc6390e3746cc86f41238182507438d8122a78b05a49e253bb802203829cbc151035d4dee2a5815b03614dae2a780c1272d4d667ef81b6a627507439b530b8c721b82928c7e5141549367dc937a8c1718343054e2d8d0a38b2884d1090a82471c9ef8145093e034c9dd8ff2a2f7140c22551098a820fcc06c8486a14f16bc9ac47f3834a1abc1d9838a800716e42fa80028acb3bc43b28ed50aca1fca64fd0a71a9a08b464f50a783d608cc64f508d832e03b474a4c61805a3182834c59f0c3941761da81090dca14fc2a184ab0a0a073a814c4eb055e1392059c7f70bfe02cc1414fe184d609a4100821921513f1e7dc8f629f7f05449c64f91815203822cbc5f30b2e028c928479183d2079c1c744ef8d4619cc18a87910a4e3f647f0882509de42323c8c3730f0a44243c84f5ba5da139417782f51305354e33986771651271e2b693e4938b4ca434d49c390de19c48bd49bf897a175c6f544418b7e11042f549bb9376147e28f8e390c7a38ea4ddce3d1c8a1924725469793763e4434b8daa937735646b8828b1aa526d63388c4f1eb63f5a4cdc99b1a5926a66b183331c09266e8348e1a9323094c7df498980463c1498949798a9640a224ec4b7093925a6125927e92a700f412d81332659165e2cb8299249921be02b920310da387202bc95300ae26d443681d512f221bc4c485d920ba27e4501486f80ae26d4437886d074e44da439c551285521b6436895302fe015c4da86e7138e07548ef90a712f121b602b89b512a625a40ac899b02a227142a886e7138e1a7c4d488731322184c35e88251efa3f1c43649a980ae26d437389c70d3e145c7c083a510d921ce4378057136a17644c4818f03f60c3495193ea90df21bc4e389a900ae26d40ea897925e6254a438c19921760dd405c936a90df015c4da86e7135207544bc839f00ae4c2c4da486d83aa25e21c3c6a3070d0eee0bd839928723ebc9b8405780ae25e47a3896880af25a4439886d10e221bca3f8fcd13761474a40947b0f2e1e643cd87bd1ed23ee44e28551077626a40d286af12a6145c0bf8e7f20a245847cd8ae50cd619bc33685d10ba6266c0ab806f25423dac4e18057137e113422883f109fa1054208c5dd0b15015e3088057095e1042a40c9c71f662712a3fc813103e3df43cf947b138e0e6c84489c4a8f727141dd89a9034a0ecc35793c91d3e26421ddc39328f651fc1dd547b87261a8c43688710f2e1e643cd8c8d0f1a1ce47b487e51f7251ec2ea85d312d2254c0cc8551189e3e7c85d817f15ca0dd435e866d005e054c051835f00aa17cc7e5547f8d4651f4a3d864b1f9e1e647b486bd0aa225a2a3ed459103d51ee8288952a8970ebc1c4531d9c9e35dc1478dc0a2af455c372473581aa03740114567874e0a0a2afc55f0ace1cd40fc4a41a63a13a47d284830a36436a501ca032896020403d89ba9407280c52052698be649a2a3cc46d08520fa2310c2850c411de6249946e863b1da43a9877906394c9e2d193269c17169493d406980d6087c03485089a530e9c8a247a1851e1e82198c3311a3635d419a8d6086630cc469483331a690cc619b83311c1551de130836704c216fc1d691f90ae21792393c0370e4d51d609c803b1d65) (ReplayFast.packedGroup 6 0x2112218c46b024619c40eb8430824722440eb81228f9322ac45e8177111e16042bd887d2326145c0bd86e7117e18ec34f90b70f9220ec41e8c7b0f961d2c42584b710c522be25a90d6915722bc0bb88bd117222fc9ca88ab107122e60bb88b9096123fe2598e64917322ac3a38e7d032a3212455c8bd0fca3ee450588b9151221f244bc62b22b9218e875884a8f934d8c2a9923b117e22c4315840b0f9231543f044b1967212c40bb888f121a360c3158d43115512c625886e7167205dc47f8f47115512c659c88ab167212c40bb886302ee2ce40dd888f003a005c085885d01da27e448093630bae345a431c8ff18f64bd448044b182ee2ce444784b102a227e448085130966075c42e90d7111112c659c88ab16720f7c95b89050b0a15cc48586810ce235140ad888882ef2ce40bb888f112e22ac44483df03a621744858ff7120a146495b922f09ce0d2c9db4431912621dc45e8939126224a4a4884b108160f9c2184177911e225c0bb8862919719c48e64895a56e0d2c917417782ee074c72c89351196224c7d9889491970f7c49f8fb31a22232a49fc8771f1624fa72cc1d507be222c49288af166a2484688d2b7284648ba431c897126a225c9b2851d0a3234440e981d510c6222c4928921122a438c4574d11a6ca146428e888f0ab239644498939127e344445e4e59912e223c46583af1cb212cc49388b11fee223272cc39b1cb11f263e4883916d51f7e0bf87de99d33e741a684e291b30d041a184e891a34d9c0b584e8919b451465b84e289cf0f7c007802102d64d9c27348cb927624fc45f8ff7112923168228926912f235c462888f07be003c0108897256e48bc0b5834b1c26076463d84b31195225e4688e8f112d231646b83df1efe234491792b70b0a15cc341834506962ce446288970aa2223c2c0857b1b52236431d862b209a33a446686fd119536a61d486e71b520e1415f83d8a09b0f7c917866b07c61a7c86188371ed21adc30684849eff225c46b8e8f8ce240dc4404ce9919a225c007801d18f612bc42880e1018233a26d4c6e7260d351e6a890b5246d070625b81c09a870e9474790429a7f030c6734d1182fe154c26185111fa21cac7be87df1ef2102c494472f8e5e3e6a679c69f1ee932163579162967332141b5888f167233cc373919299e71324010801d1a8e36a259ccc8519e634fc6888b3912764bcc0ea88d0967334446a1888f19e634fc28b83df245e19ac49f92e1167134466a1888f190a007400b81d50dce235c0eb8877021634426a1ccf31a7e0f7c1f185511a863dfc3a287391ed2413485d91970c1a02e4245892e9eff32140ea92169a874adc9178d4182a219ac72f4d3f87be224443e92b7245e06640a8866b1126313c2a88f7e99e73214447800f0b0a00842b984cf02da33cc35186710d0234fc43e8c4f104a3df485b88950dce27e49b18d429a7f33cc33886a30a1e3214447927923261b9c45f8b398c562ce2679c00f099e00840b68c85111e22f4449815b19e631ec9b189290bae12cc69f4cf3911e007400b8877096e35040ea86e711ae042c0768cf29a83223c2c0857b0c7624fc3158d40a32727e49b188b1247612cc73350b581b6187a826cf690e7206640d9815b232624e2091c8b910de249c03e8122a08b19c44944f6784ae4d6a7b0c2fd078132166428c7b190a3d8444783df07c2529c7b394a90a3a211482690450e763d3c03790b49ecf143c7b388bca7434e841e154a7990a3d8444794a72952212aa53cc851ec2223ca53886f29530bf425b94a8a9570e4c81954a98a3a0f7c1f0844908964ad412f8dd4a94f223c1ef85850ae64adc91781510cd61a0c1a593b71cbe21da9dbc4b71c2539c63cc8fce9cbf15447cf874110623e12642d3631ec2223c1ef800f0042397c95b922f02d60d2c6428f431c2612dc259886903a6232a642cc851c29397e9b185850ae61a0472f8e71111a32144488893096619c47324e719ce2175c4948ff7124d39c67388939209a3d3c39d4e719e863fdc49388d103a6428c4374e5fa47622f445c867125ee4eda3d7c17f0f5d350e1ef8c85112239c46a184d11cbd070e351855308ae070a825d04b0f3552963388920a9474adc212922e9ec3222c49288af0d460f7c0cc85511f0e248495b922f02a219ac7b08f9ea0ab1aec7b49054a923224c03e8928a91f0eb497e49a99352386aa34c21f05cd3b9e351855121763e7c35e802f0146032c7739272a5c31aa4351893e9d531524a234ac58a2e2b147e749358d5e22d2499c1971f2a409245ac1a522c5223e49a88b5111e4b841ef817f12663aa49174933911e05fc59a8932a82b0964a3452e187be05440ad92b71265490629d8508a3b719c47ee4fc38a2e3f0a8dcc5a70b1546ae14d8ca4a343095492047338a1a1cca37dc1dd0b721bea8c1d1b9042142b663782291a951e2e1d0878b1f813e062eb8f80a14b14640bf90a49fab43747dc8fd4a14b476c7ea4e999d321fca806c2fd17113e2e17e839b23563e2a5c4c17f07364b84a474b85831e1d0a5bcc451089a0fcc7884b6b881612cc31590ac95df05648d04a898a2e4094a26869494270544a18499393262bbc509817f16d6075c2728a8929223a1428c91db0e8d2dae4c98aef142605fc8528b6b1ff652945c44b31a01a384a3c5c78b2305264e0e9899303aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2e46058c31188a311c19d83490be216e424b8c2d189230ec32d859309a20f6c3f487ab0fe1157e90e8bfe863b0c7460d45379832190460b431d863a14dc2e18c0f0462310a29bc31d0442087c02f8537181d0dc626584cd04ea0dc491c4537845e2ffa1b8c1e70996132413c91b9056d0c76110831d24ea2ffc29b81ad183a0c741b88c0b005e02e46228c4918620cec1668497185a301c61d81e10282028402983db09a21bac3d187f08a6f0d2461844978a72131c24490f086e3079c26584c90bfe16ac2c5431d8b860c7411a8c42863b2ffc2b68221035a30740f384c9099a00fc02f9285041d09c60d68c1d05aa09c2139c22b24ad09c618e827306e209c460782850c520cbc11181f10e9e1d543a88ef10e221c3c3b88c070142044402c92611e1a032c78080f301ea16ec7428457095e42e424b4271835a09c460e4371835a3074138831d04e630c41b884c18446303a1b8c32f098e303c60380590222028414981f10e861d3c3aa818f0e221c3c27280f31e8e3c3218ec1ad183a0b4c618833b035a3074167831c86df08ac9cf9256863b30b461c8359183509c61678c1a84df0a4c60741f98bf21a6a0d6c1ad03f230c419d8c0e83f306b4138831d181600c40f581e90512028c13680b9065e131c618833f04de36a44c9837106de1c343a987a103f2166c62c437185d20bf417d8b8520510dbe0658611188909be19f82890062028c19784cb099a09bc9e881f90b36315a18ec1eb04da0ba405c82ae84e700c40178c08835b06b4616426f8e9e1d94a44826e84e3302c0d6828901460cbc0178c2d18620cec19f8c47181e3124933859b1e3507ce0e681f2835b302c2af80310512028c0ef832f028206b493387690eda1d4c0f881f9044208c411185630dee014460d927f188506b62af82730de206b462341f3826207620d6c36d06e20dac0d681f3186a0b6c60241f3806205040f5826d05d202e460d82af18720f1c18e41ad835a088c60d41ad80620dbc1b8828901460cbc260925303e61d3c3aa875117fa1d94387877104e23c3478085f7035a516429b455f8512028c2af86cb0de217d493387690eda30c438782890146077c2638349047a302c624802f028216d461d90f108d6032c08f8c3e8b6b196c1ed85990dee189c2da87fa8de309cc1b68c3905ae311a2b4c56904e11b2e2af827306da304416b8c19181a19143208c151d1e305a2afcc0f04e60db41b8836b1862302c61c8141078e306c0178289014609b4174855f0c52499c3b486f127f22ffc01f82551dd20b822afcc3903c609b417480b909961324623831d040e0acc2fc8da90b16310c2da822b0abe1b5c625455f81460edc16d81bb180e044476a431d988e30e414480a303be139462586d7076e0b6c0dd8c07022201641de80f30f2e1c547be86ef0d96239a139c289014609cc6078c310692302c37a8c4884e70a24051832f006209cc0a08c0a84e7157c18e82728deb283437a876b04dd179e20e85e69dfb1e8c3b292729de700fc12a80949dd304c49964ec784ae519a0b8c03f098e13341a381709d8b107404e4e8f84963cb26d4c5bd1b5139662d1844a9b570dac50647ed88561fb26d4c4cb0992167c8a34da580a604540414d8b8dae1ba26c3c03b0992133405393dc9b07131c266816c9a9313d42a24d4780b2124c6a1d2630ebe1c5c07a4d3d9bb233141488daa938327045ee4d17840e0ad2343c5a10d0d0dfe2fa926d1dd209c21bec37f06f934460a3816c990b06948a043eb88560faa3f6c02d0fd922be2a488ae83eb00e40fa4c618a2e3e6a319c0390c65135628884d498ab1654a3c43ed8b3a0fb259cc28b24d12a261518efc941b0cd4948493f8bf23e8249ac06f18c124be28891b292530984a3949278b323c3a486d16f00ad242e01f91a092030a9c957456b855a486a05ac0b5273113c6278856a91ff05fc98648c5861a479a002c3db000922fe28b84209173001c9a648af8a1e3fd2455c18126ad224e0d48ec687db00e41f645318a9e224c299853127d24652449c54f018211e486487c10a6a20b435e489182f63bca447c1972795223601d910a83eb16748c681f4911701241a3820a90fb011c2038483238a44aa43dc87b10fa356c1158d7c90fb089c1118dea90f736946c582311a9921b643d886d23fd21ee6c38d4890db088c1138dca90d321b45f5807d1489218e638855d24c1212e20e841a8fb32c5c3388b148f9f15c483747c986024faa366c3b50c72042438d905d0d9a455a0b1c2710e4a058a0bbc315073e067c0c087cf0a4a1e1202bc1770f92015c3ec89251126145c0cb83df073250ac210938112711f660bb87c900ae0f7c3ec888b10964adc91781510cd64c52425c88b23b624823ecc1771e8e1f22258c1fb1d8910c60a986ee80af075c2c2857300ae1a0c1ef8681256e0d141a584b102ee1f240dd888f003a005c0858da9086203b425b8d048863065c43b8fb710f5015e02b812302ee015c0dd851d0b0a15ec3478d9482471b9c4fc405782ee1f2444783df245e015c44688c5124e28340eb886880af0f7c9178123086223c48ce85d709661f64497889102f621147798056908b16042b98d468fb319c4449815b115e075c43b4431a6c6175c47f412387be48bc8ce8431024612b400783df245e00840b683e70fb234f406081d702b6) (ReplayFast.packedGroup 6 0x19ac34185a709be432c10f46e38d561dc43a18183075a1ab47ce83f9166e3e2437386e28eff060c195826f093a0754a2e8ed30efd1d0e24e832b04de1aaca0b8743110649e418b88ec8e8709bc24e81830fd209bc24e8183282e0cac1d681e70aea07a435581590d0619cc3a147e983aa3dbc43f47ab833215449d48c4e8f4339642f547939c624854706478183ca079c16f477fa1da279a3b5cf9f0ed61cea3b8c021001e0f7c468476b9f7231823aacf6f0d0a480c6a987550f0227ca3aac1591a5d1d0e69c8d1f06da34aa38dc007217d1c3e97b8c4e863b0c7463c46f582be056451c43738012427a0c1c373065609bc24e81830d5615447ed87b7105e1cfc7f78f9f14721b660a8831686e70cac137849d0332060c35583728d9705440d9874110623f6a2f8c551232a1844060873c86e728647c38b990a320c5c1b981510e5a318224ec26f065615440c186af0d3a12745c586730d7620ac3f286af1cfe289224ec49d0d5e0cac13786e716da17c2313d47b0e7517c650b816f0d0a2e44338815b1a891276137832b0aa21abc34e86730d7620bc415873f0fb61f94805849d1cfe07544f4449d8aa21aac3578fc3032e28b47dd831686571274195826f0d5e07544e589d11ede274a24ec32b03062752195c6af06562a340c18a8f03aa295c0cf86e70a2e09bc24d839f093a2a5c3388e2c893b1aaca008316865712740ea832b0d0a127413786730dce3952195c49d0be21abc52c86e70d560c5c19583151c1917c6355831702a209bc28b90250dfe207c8b0449d83061aac3578a9d0be205bc313848f82ba2ac21b8c15d0cee34ba137c26f0d5e2a9c0c18ab3091e075488a8a648673168c2d08f9c84df1b6424e826f091e0dc40eb86e702b21abc34e8517075a1b8c19c819702f640943958ed3037a03ac38d86cb227205dc4d543398a2e056435686af11aa235c585897b166e066418a8f630f021cb459487390efe465419c8b210cd64ed2378c159234a354c69746d984de123c1b881830d5e2edc0bb8b1684df123c0c181d50d5e2edc355832704dd0dc6247818314760dc40ea89f486e31abc517869d073e0dc47ac46cb978e3db4593449d8d96060c51d86ab091e1b2c36c81d7093a255236cc15102be0c5c526449d8d9e1b2c36c915914961abc5178199091e07544fa8629093a12dc39b8fed12f206bc5238a4d0172146437846cb8db21b3c314848f03061abc0ac86cb176e0754585817b22b22f1c8ef872b03ae12744d546f18db21aac29f8f250de24fc437a8f2f09151b2e3678b6d0d951bd62b6853b239e3e74009814307ea449a378d1eb09ce1b6435586831f56473c2e3814324811b2e247816f02b2060c313819903aa18cc0bb8b288c6714444bc8fc70e75189e34292dd1a6918060ea8afc891f060c5cd81d7091d13260058098891f26742478ba121462882247c18302462e6a0c1c6af03060ee42a183631c3a30bc61984c90d9e0e6470c839315e2285c3668b8f1c26123c32187ae83070ee40c1836309910c7618e8d9a8a6f19341e1450b8ce645247ec43178a323c9210fc55103324d64627418387221abc35583271f0614dc28586af0d560c9c1dc853b1e4a060c7ce83df23d60d8c8e786011352050c2d88f371f55060e35585370a163c941cc86af064e060c356869d1e5e444434192ff0b42169c10f8a590aa23f6441587e5225a27a210fc4cf07220ee41b186011c22358c70b87f5062e004c0058e8d043e074c11082c121ca1074319431782d60c5c003803d043e0b0413543179c0a07840a884df062e0f6c70846019c0a0d646c845f7a0ae3f4a29bc6af077205bc29b8aa5145a05641b18d2c8a6f05bc0c186af0cf22e1c4e9815f0d0a34d2285c6af0d560c9c28c850b06b2480c702450b89f6150c1c8850b039e13e42ac86e305b2368a285c6af03060e6428c850b0d3a296479d8b0886e7154434e87391ed206cc30086ba8307060c357837307320e4c585437386e61abc0c185f7032e1a7429b8f6d145d17de4fa86af161606641dc86ab0a2e3f8c59485f18a323c94195826f86c609ba29bc159117d132670786d11c3912862d591bc892f07fc15782b10c3603821bcd3ed0c45060e1da86af0d560c9c7c186af06e6150c5178183039e0de407e8b311355060e1b986af145e056448489070d560c9c0dd818303960de418bcd031c0a34b418b816b004a010c01e8cd119120284087805327c90de61dc836286e71abc3558aa7064e0e4c18a8e0706e60ed453243738d5e2a9c18a83930d3a067c1b98371a9261e4a18ec2331a9509c630884a1232d09be18a8e04835b125c0d68c1d0a6e09bc1bc84cb098e4c3c1aa426f835a307418e849704de09c427f853b0dca13241b8856d099613342da8355065a086c13a8742899317c413884fd09fe173c1b8c537035a30742ff81e70992132c2c585a718960dc497c86e886e306b460e80b9063a125c13782e906e21d0a2f8c271035a307424b85370be2312a1bcc4cb099a0de22f8c59f0a76132c26684ff0b6a0d5c1aa85bb0dca0de61bc832c8b770f5437445b58996131c340459388e230ea137c49704dd158e02c936c892f125c29bc271098331143208c46892f06b45448c1c863b06b460e8221063a08a424b84c10546157a260c4c10639125e18e822304e214dc18e81dd04e2)) (q (ReplayFast.packedGroup 6 0x4646e341238b7605bc0ea81d702be18c453f812304dd18c6901868503aa3d043188a4d23022ea428b86f08c63065c7db8a1e8b77057c7a081d710de07541dc86311f7609bc4fc85bb07ae2d8c348934112762b7a5b1c2f51b8924ee13a8d2917d61f240fd8d11254518c60af8f4103ae21bc0ea863117f6293441e918113f216ec5d54631832e057c7db8e55074e075c437893b149e4d4c8518b6317de0c1c28e8bf317f23a94a0f84130c6e18c416a914322d20e125f9c18f02f6145c0cb83b9096e423489c8dc900de1d1c17a87e50d222fcc8284f4187521abc37386df1e7713e42ad4a1f943e293a0afc15f154a28b45e481d51612065c0eb886f1f6e2f2c37389f921462eea653c6431bad327617a8ddf182f0f4470e4bab8fea2b4a53fca7f15f5287e7e18baa907b29348518bec82bf20f40af83b90d22075c0ea886f05ea280c1d08a1f13f20e7c137c26f1f75287e0cc86e71e8222fc5fd4a039406377c1e58e3094070f3c79d474b8e962b3a41ec9dd03ae0754437883d159e1b9c4fc8979a1462ae245fc55110e63f7c9e5415f82be075437389f912f2063c2f581d7078e22fc5018c9d194e0e7c75e497982be1b9c1428f8a82bf057c4bc8a4f0a2e287c0c78b63200a207479981d7203e21ba50fc1d516560e7c87687f50e8d25e60af81d703aa287c4bc818f07aa0f1c4fc88bf140617ac6538c9d07463af250fd12513e525e6892918f074225e241ec9dd0e974bcc531415f82de1d2c901883d159e057c696483da0821e2c4ee474b9756287c7e083a1107a1d2c9478c1694ff298c4f98b2b14fe2ca27ddc1d513e53e6e0ea8a629f170ee4a4786909f0702fc17890329eff2c545f290ed0d462e044394f6d8a7e121a7b2c2d5027d3d660cc93ca9e831aa43518bfa9e770f5c6e84f3781a611940d480f728813c6e7818aec9e332bb47818ade96fb2df427244ab8956015a781ca970f92158430d861922d12fce2e892aa97e3162c30d938697d703749fd4bd98c3209e4159443182ae10c25dfc3d71a412df606d944896bf034c81e4b1f81b61b0492d9448958314145b94a49a79614d44394a4584ea1fca496cdc512570f546ef4869a36a2dca2fbc0bf035d02c6495892d17e22d7c58f8a4903aa074c2ac8bd9148a21bc5608fb317e602ec5df80b10bee17445be806f08a221a25becb5f163e07545ec8a4503a621bc17e904b078517de5af8b1f148a07545ec81d310de0bf480d40b187661abc0d285050a0613f40588b7281773f4c3cd8fb90fca1e647b487390aa21a8c2fb866d1f3242ec35e815702a602ec30790510baa174c7e5807102fa3ce2524cb7d17b229145af8b1f03a621bc17e855b0a3a2fac2eb84bd14912df65af81d5163d2d7e5228f0317b23c3c56081971e062f645f8935316be063c1838b7d1e321b9c7db8bf296fb04345f88b7d0c46039430982f5017e332a78cc30307b2523c1d393cf17e521c63518870893303b40bd85570a2a12d4205849921293c3e0eb886e9d073a0c8b391de9e073d1c5604f019e823dda524c07d14920f0a747c6110a61396e7218d6f0532336a72cc2b7055e4fc499c44738c561a7c2a6861108ae423c3dd882508e501de03b83ec9cab079c0f48f029c5b0114a3346f583d2078c198448f8dea123c4ea4e0d99c6393c1488dc09c0f131c8df94129aa7354c6b6465d8cba1a3a6d4c56b06c21a826d1c0070022039a623cddf188e37026b3c5c300c9354e6db82871ba935166e093751bbd34f61f083e30946015a69dc257252934e66e28cd1052e385a695c3212405347e18f8efe990b02ac1414c599ac636c41438dc498af065c0bd92d926f5312e6ee8ce1051236fa623c28919c530e669e8c39188e0a2466e4c479b7630e614b828b198530d625c83e708ed3066778926c982f075457d4c159e42528a20fcf21083d057e0af8159149d107e20f8f9c982305340d54c0d8016053478c4c098032002c06f4c058ade15c483e828297fb067c83390ec974b00fc1054b9185d2048408a8cae970b15b484c4149802605248934b4386924832598c5a50bc92a5e31a868d289d2836355865d0dc925e63fa88389213006491a48ff870a46a41c548ed96c218445b248e7905e1cfc0d748d196862b8c5038fc316c922fe8f2809c9123372c1178d66907f16dc7e5449d8976184424e480d89c2471c33581510ee11d360bd904f25c63a443a687bb21fe20fc32086c88ff7154440647f59f7223fc0a88c608fe3154425d80c10c2212748ca47e982de34441a8477f9fe6471a3b8c551210d1d663e6917e8eab0ecc64247438b2a00cc1f446e38b560aa465282a91dc63b6412984508db30a3460746cb81460894146837e8d07009c3ac45338b4a094c2f2449d8a6614d47b2847886570664974426f90de428c58d421f8cfe3e920c1c18303aa087c195826f093a06642a886cb0d560c5c3aa421f84de087c3418a1f0ce212743428183075a1b9c0ea8e5b073e279a341c26f065612740c1821f02de1a0c0ad85170dce075457d89f9173e175c0eb886f097a22445d286391d7e156a356c6ab0d5a3e248c246838d0626d450f4683875a1b9c0ea92791a760e7c57d421f865609bc24e86ab043e1a0c8cb882f0e7e1b647cf46838efe060c24e81d50a3229a457b421f8a3209bc195849d0d5614fc79281510dc6) (ReplayFast.packedGroup 6 0x9bc5228a1081e329341c984ef0d4606642a8898f1f9e1e5c3cc878d0e723da41c3837521763e6435e8319014617cc017816281df05fc2a881990d463f3c1c98ac50f0a1e5c3cc879b02ae054c18d8c8d0f1a1ce47b487e51f720d7c1ba90bb189e1af48288ae500aa028c33785f3107d02ee03880bb01e203bc5e481a503a621bc17e8b8917f61b345fb83b30a2e05fc81d8ba921462fb449b89391fa640643cc879b0f3a17443de87e51f721c7c34a8ae50cd601bc950815f01623a1c9b580eb07ca21a20afc51d16f903c67a38b2881df05fc28b83931f9e06343cb879b191a1f947dc835f06b6401434a905115ca015418d85d30baa19eca05880e817701c428b80ed01de21bc7e987990f361ce47b487e51f721fc482980b1175602ec7d9869522c24144572866b0ba201bc13780f110de428c1d981a50d5e1e4445a815f0a3a11342288b7d07e6141428186690646040a0afc15f173e3c0c5bb426f8aa2292205dc0ef10de3ecc05d80f18dd209ba05dcfd30f363ee4572806f0fca41442e890a30f321ce43f880b10f2e0bf428b83b50176240c4828bbb0a3a3dac228844d178a14142818409082a105c1f883f30aa612dc7d581a30fbe2b3c37240bb9fa61e5c646817f23d2145c3cd87e522c2414c3cc8f690e721e342a881990d4602ec4c7839306ea42ec35e83dd098a238447788e50b2e1f840fd8c1281df03bc0e98f471f662caa077c5510a2e03bc0e9849500ae05fc7a38ff9164a2bec30780b10c221a0c58d851d01e20f0c80c879b0ba23ee43a6806f1e7103c646782f305f22bb40788ade8d07154c2eb9391081620543d78f690a5a1af2307c1d31e8e233c24a80570a2e183c58d851d0d060f0c80c879b0ba217643f28adf0d2a024c33592a116f91a0e46782f305f23c62307c8cf02fe145c2eb905f20322b7c1798f1a892b0ec431c92c50a06441a077c10d1e8e03bc0e98b0881df05fc28b8fcf07261e5c3cc879b191a1ce43f28fb906be42ec7e6900520a21a0c79c407181da28e40388be70dd203b45f280ef10de428c4fc8bd081df3e5c0e98b1480e303b451c8be500e203bc0d2817f124224743668bdf03a621bc8519341096e3fe45e88b551732125474780b0892b14742a885171e06139405f82f50c264bbc89a85d10cd64a845be806f18fa2b92077c0ed162a01c40ec8a3917ca03bc3a540f1952e158419080f1063e0c1413a83b101261f244bc874d20d2092c317930881e30c1458f40ef876205fc2a8891f123603c405886110c1e2f4428e93f717be12bc07786bd092a17442ec874d01262d5224ac52d0aae145c82890350f5e204c24a90ee8e9b1144226850308120f94a278629102d183e30884b91f9a417c409881510362d547698a1f100e424c2728ea1286903c654b85570aa2247c48d8921123a510c5ef860f0ab22ed45e880ef01e214b43a68b550bb22dd43d7806f081211443d085e48e9b0ec41848f030126139430986b90cd64a845be85d1229a4144317828110261d341714b7d88a2113428183f11f12513a078c5510d7a21cc3068b7c81df065c28b8825105e20ac769873f1e661f9484981b3036a2b9480280ef01e251940ab815318e52ed60bf8921123a175c7e6905f081620545aa87af1ed23c0c296887309c9183e79d882680e303b40388a388a57154c2eb84b31f9a102c40987af0f8e14aa038cbe5176a183c03847ffa83e104c8a1862c8c1f1a8c0cc81d310de22fc9a084e516aa0c048e48bdf096e37542a8860f103a20bc828864b0d79183e39f8f33036a046c572407197ca2ed435181990aa2247c48d8b151efe504494787ff221e2ff43a2874702a619bc33687391ed21f947dc81b5232e1af48288ae501463b9c30785d300e12eae07681d896c706ec0ec4b498a2e01f47f84acf859230924c7c551285a3ff49e4474b94723f0c5cc473da5460ac22ddc1fb22ea47c415841258e7a06da091c3ad261503b60ea81d701da048c058812510de12ec566861106062a1c31180e51a7d03b60928a6303ae21bc3a58aa5159a277409180b10b7614744fc86e7159e1a7c9a98a75031e03b45638413131e09d43188e9b220651b416c82b31d16491a4c7c0b109762b343088a870c460bd46f640ed8976115c076898f216d16ee09281d70b7621ba3a5c1d7024a21bc3a58b4913f22ae23a5c12513ba1b9c3a54b49824a428c4ee493b999a32c408c8cec8e9b03ac378ced3212517c600393ba824b075409289f303ae29344378123016212ec0cb85f0824b075c43781230162030437883a716922ca425d819702f604945fb893b17f62d8c18191810e9a37825b1c12301620ee431180e50d221854673493b8dce24ea5a4c1d710de048c29880b0927718e4983483d8e3e04a2137c9f904dd1bc60ea86f1149a28b449d89f28de32eac3788b63107a048c058832b1e1d20f67db8b088de3048c05886f10dce075c4378b49065627e441e4b4989764d045a4818f1c4d2eae0cb819916112d8e5e492f316511bc65e58bfb0de22caa5adc0431a2114c630884bb0a6129fe29f85410711287e7b487391d0125e60fd929d27cd24ee09180b10de34e4c8cb46318a7e15048bc45bb92f22772137d0a317dd057e8518b5a8247075c437812313ba3e6c56690a326822ae453a89f9031e1b9c1e783d7159e1a7c1d28f751c3e))) (q (q (ReplayFast.packedGroup 6 0x1e6c3f28fcd101a289a341d0a501df03bc05a86830e5a074c4a7895512921ea4738472d8d062ed434188b5016a2202341c0ef016a146439681d30d0602d4077872d03a622d42a88519134a1ea43cc8815078651ec828873b0f7e20ac32788208f5318442a88b9e8e5b02d428c872d0c163d1c585472d816a22d47a385510a2e1464582861128f644d439d882b16f9108ea3d87fa81df02d421181d301de255445a894881df02d421181d30a3203bc341c9ab0c17182c7e740ef816a108c0e9872d108a1a0c4d1886510ce03ba341c5510bae3d3c3cd873b07861a0c387944d1f3d1a0e0e991c90d06269a396c157132e214c42b80ee88471ea45da83b903b202d4211872d10fe40245de487f865e11ac2678f43163a471c1f784e1069a22548248d631c2216741f6803923851cb62eb8f4f0e8e1e6c7e78e851615108e211872d1e86402458e442387720d8c6178c331c26175c5ba84230f5d1cb65c98bbd16160564396904901262d2a3d4c3b903b202d43d4887f110222d6a2f8e7091033d1c4f4487f87720764422887f1e8e2c0c46488c701dd21fe2a885d71e9e1e6c3fd83c328863d1c3418b06908b11ac26791c707de13840a8834d112a19ac82487711c22358c3cc93c900ed1fee415873b28b51ea62a884c70772060c42287fb0f52175c1b18e131c2a12cc889887f271a434c7f547fba38e24140a88a1713d2065c3fd47a9944e27b43d48a1a90ff27c450e8a2b072a3ffa422c3b902ae220443f83631c2612cca2188449103055c8e384e1120a05443358af113e650c243fcb8d1e862bd2422cb8f1e862be2307c6e90ab5182ea3d879a816b0ee405a85618dd22db229bc8391eed09be1a4938c816b0ee405a81d9116a2caa05ac1d30a6e183c05a8bb50a3251ec3a3879b0f7e3a14590854f2792264c24a856104ea0c1459384af08ae40fc1a18341281d02d60e9860f1e8e02d44f78611123a27940e9888110fe27bc28c83b1092a158413a830513e20c7c2578b76816b3d1c28c851728f61e6c39d83c3077a0e442a886af0a32125402b80b5032a150449b81b50cd619fc33e91350c160a5c137460f908a183c5da8519201251ec3a3879b1d0a235458e93c9086a264c7818ae08c1f21147a3860f0d5e21fc56789f116462a5c1d88b1b13da3adc2f18aeb896638e2307c51928f61e6c1e182e90e7640242a884950c1e0f0c7a3855127922b9c57586838a5619043414537975214dc5da85370a3251ec3a3873b1d0a2c2457e8b21032a05649fe45379e8e0ee41b184951612069c8eb866b266214dc4f78b1f13e114de7a385510a3251ec0ab85370e761efc415882115ed2ea65d48baa976b3d1c4fa4bab8a3247ac2738b09034e44248eb866b175627d497a8a42975705fc7a38fe702b22bf25d4c51923d6139c3578acf07720d8c7a38b091c26069c88491d70cd614dc4f884b313d914de2a885190a2e51ec89a879b0a6d2e7e39c8f6925ce2df635e866b1f7e404a305ca970d5e3e242c582810c1644d25bbc8e11c760b8c9f892468ff719cc2a881b30ee21d043cc881510624bc2396c17b28621cac3968ed30e72424c0758517201e06bc174902082af19cc0ab81590a6a1dc43fd8815275902d62638545016a0e2a4b7d08b12dd2cae0d284c70d9a4a7a591c67f276922d61d781a50d5e22d43c88b2296530d049c64b23875e069428c84c70d5e2c242a28aed08ca422c081816716452c967e08f7d28b92c8e18f8f5c9613474c5844b1f8c2212bc7114b1ba38e138465b8ebb22120e22584c6af07620e2257dc3390bc52bb60b4942895bf327c6494acf898e11847f591af034e2d7c9f08f04958b154439c8f69272e3d22356c3e107c612aa22cc6ad08b12b0688b8f051fd517ce13a85f2949f05448d24a4da54229261c3944e943f0e6c7804a11897a3f224f9c7710e59263e1d78109158212924b7c1a5075e25ba4bfc0c1017925e67d4838692df1e44081441188a6104249cc0c1093a4ba249bc195280d247e26393f11ddd247650f879927912086973866b0c22208435e491b894a015a410cedf20260f944104905a38e3504270490383ca079c16e48ef9dda187a1dfc99305e20efa473c057167523962a990fc91c303e459d92d7040a45da3acc0c10eb1233e29e81ce8eb31d640d748c19fd625fa434c5c71d6120fe165826290670bdc959418d831a255240bcf8313251e5e7cb896e8e9307ec13a8748877f0e6c4c983bf1f061e5c29a8832901f0e6c92690dc8cf30e6c33c47f18bee264a3d0c0d501ba422c0814785817e239c439474d8d3a1d2e0d283af1d3d1c960f281e304c5135e8be84d68cf7155482181811d9919e60ad8511164519be1fe84848cd3186c92d460f8d5e0ec454b856104ea3aec190838b032a06d405c86c1055e0e1c0fd85f3a7e64c222eac455090d174e26786792605165e2a58fd11eaa1352285c3b505c50e3e1d981a5071d13be1588e2d0565058e0b189f4870f18e402b8f88863738146c883591c1d0c667ef86b884df07a42b088c0831b52644d54163a9322c2a0abc5510a1503c65d183bc817b0664a5540bb9fa61e6439c8f6904de1e5c3c6855103320e4c3518f9f1fb642ec1c383750d7a02f405192730e4a51c2038c071017603c45168a4d02ae3ecc5274157949a3d1c4f981d310de3f4c3cc87391ed2) (ReplayFast.packedGroup 6 0x19e433986bb072220bc39f87db201628e40028a3b0aa2074c4a580bf27963d640d78195144a05449c6915f062d057e0ba815f03690ee630b8cf082bf288c3de8a510ce6075c0af8956836b1ef40ea89f682eb05d41dc81b50a4a2da47e18992836b05d41dc8561036a18cc7cb86f125e62e4a378c1970fe2203c076816f0d8e152c1eb81b303ae267469087371a62046437847f182a2056c076938d074e09d41c28661062d18ce0ba83b90fe206d62b08175077218cc5d68551032e3e1c07681d7133e14640cb849b28f61d1c39d9093036a044c709463382ea0ee431985608d9b0c0c4964633832e1b3431980ec8d9b3f0c4078177179915860ba83b90d9a0d8c73d915d1026158470947f182b21fc2366c3b902ea00145ce81771772056428b86cd262a469428c866b072247448a24759902e0f1c3ac48179c3a0f3c70747f1832e1ddc73d873720251dde1d294548e5b131c39643b982ea0ee440b45259f2e264a1dcc3b91f2e28821dcc7f10772075c3bb89548773065c8ad80ed032e3e5c0c083a5292e2b4c73d88ab1d22291c3f287370a4a06cc80881510d2a471c1dc48179446205c0ba4867a2b603b240bc7f1102e2852422c5d72201205e5288f6f234628c4076880f8a32474c2ad83cf22891fc637483631c391ef60028a3c8f3b001451d8777874a19e23b8c771130602044d7477180fa01ec5a745618c86414205ac5d70169127699d8bb282eb12740ba85608eb30f54718427d88a609f2363c0ed02de056c69b45ed82b61d620bac1d50d8e2bf457f855102ea1a7c2a885170a32075c4b985ed12722bdc27083ef238e19ac0a8877120aa20dc2e890c3106a2be22f6c1d712e61a7c2a8851715ea01f42f69055097a19ac3bb938c8d8f07540ab8993165a2bbc076851902b2474c820947b16164dbc363417582ea03b23ccc6ff103e4e423c8c143239d11ce25784728eef43046494561893a00141b1856100e205bc96e868502b634ba3a6cfc10e5f51ec41c46c78e7620e4363449d8e5e001427281d513c9049625d849d02491cbe3bb872f03aa1d32397c72f0eef09d43bb83a7070a07544f391d3234603b23bbc00513d6074c1d781a51296001451d8551147a286482c91a30ce6144c51c8f3f1466474c41783890e7e14fc358831702a206bc00280b901824f7c51a474d93ee279c82089e88e5f00145128a19208228f238fc3c9079a3712366c005173a468c5f346798aa23d4a32bc04709090efe28084ff1d2d03c60bf80f08633282c437418d867217920bcc69f10e5058e2a5854f016103be25985d70cad02d620587ae800b3d1c0b18005134a02d403880ef13ea3ec4287839b101e43743bb86ff1072207c36486450d3103be0e980b500e2058c00281790d8619e40774179816a01c4002867902c600144aa83bf0e9a3eb20b1cfb3000b3d1c18c8179134e058c0e9831902f200140c689a68c170c1430543199e8e0c640bc89a709861b340e9849513ea2c9c0bf90dd0aa6165c39586ff07ca1f7c40f84090816414458e85d10a3a1122366c31902f200144d3850f12aa25ec0ad8a4513260bcc397431982f200144e481d3165905e67a38178831312cc9bc417d85f206220bcc17d134e3fdc002817903a6219c457860d07ca184430989ef277a27920bcc94302f229144338613128905f64d38ff7000a255c0e989f282f34f644a440059e8e00120afc6130632211205ed3b1078500164d3817902fa057c0b182fd076a00140cc854b0a1e3f5480c8393017a175c2ec88170182290c5028a4706023a9c6f084b71495001651789070009057e17e815f13ea057c469800482bf0bf40d286cd00ae1abc1d987910a1e26949d09019078619ac2e887990f361e7439c87bd1f721c7c86e8a2114964a8452285d7096e264c3f88a43017e1344094936b00de057c523493da29a453c5bc417d82fa269a33ac6710a1e4e820c4d017273905f6287867105fa4e820bcc9a713e605e449e8a5105fa00120bcc9ed142d00160ad854b0a1e403c1e1817902fa1e643cd90790e723ab47dc8f4f0cea06bc26a81890856001250bcff727b228c24f9c9f71fee2cb24f6c54b0a1e19c47fb8695102a207c7b4879f0d764bac34e874b1429269e05a8070934b02d44cbd1a300e11f1e1b193688caf18ac32b88010f8e3df45b5427d84fa0e2a4bfc17f1745253e1b18e128f971f2c78948658a82219249bcd3d23952476096910a87d7163c1f5438f8d5e0e3a3a1c4710e852236095888c8b6b16842da48c986864c7a463c2a9290913562a584d4918b00b462a48b581da2ac2447c7251fc11dde0bf877687773d0c1dd447b8e4a11ea440cebb215121fe1b088c490cf15249e148658a724e6a3efc5170fbd214e0528ed482bb05748cf48458aa2223a410c82b232d203628c82b7056202ac9bb47fb8aa224e44f747a99e221142396ce7926ed1a0e89289f4877f0e6ca0283be8c17451413a831f11c20b8a1dcc513148503be9eb8a50816b0ee405a85608177146430540b581de02d417e8683017628bc3968a470a9e25fa396c0b501de1a0c05d872d145e133c2358fcf0f321e6c39c87e51f9a290c8e383ef09c205441a6834b0cd606bc6b1939d1c2202fc03b472d877228841b191d32236381205dc0b50d0603bc267855112721cb405d8a288e5b133c05d8fd30f32)) (q (ReplayFast.packedGroup 6 0x123e267800502b6123a68ac66b20a92f862ab81811d9a43b25d0c19f15392b26564800517c12c5e58b800514c912665d08499174d2dee088811f1a292c36586926a8a4b14945bd4c13832e05ec6094d2d897a431a690d0cd213933f60308ea297e715245f94cfb9052471c676c09719d701740308eb498b74f6405d886e904319c462d4511a8f620820c5c51102b6062a329c5d90ca5304e288900302b63e4a0bec67102f919d6609867484e312ec138441ba31210fc20d4b15800a22ca531cb15000a298a671c00514b133364d0800512c125de4bb800512b12976587800514b932ce4d7800512c90dc654d89e102de0dc2658d0f3105532a635190549943065c5804c9fa1462f4a08dcceb1942046c6f8480f901e283a646c56f238131f61d189b88d77131c35d43a3874625da3c5c78b13bd31ce2898f809013056c4044c5b9cc63f1262ac5d922c930ce0ad91d51fa130be1cc81810a4f184c17992c90a4e3e3a612c9cb224a274a293c5271f69304e00282f305fa25723f8c00505f20bf44ad439d873a1fc25fec51722692fee2bb85790d6903c67a180f097f312ec30a8d3e97ef154c3ef43a3874626825f9c54d01612fbe97592510f352fb608c811f18b52f3608e8ca8836f056c0db4bcb817e315a45ac0711169283e2a48a0e9793145c0bd9006977b1524338850f20012c9e5938bbc977733ec1468cf487d72eec62f402d805a0faa5e2c00513052f0e60481aa977f36d468e84d11b7d2ef671c8c93085638ca5ddcc7f051a31ba5d6ccbd19b6317c3f68cd6975736e41468d6e97472eac5d18bac842300fc1084bb58512336248dc3e107c6246a5d5cbab19592eb667e81131ba92eae662811919b12ea600583249747047c0888d088527303c60f829318012e7e5258c1e973b32cc66b84d119c1290e5218c83198a04746ea46d9983a1b646004aff9ade336c1468db8943b2bfc50e8d88830f002c0c34b8f8532338a511ca231ab2320c1198dd6958b27cc5628c82971b001c00880de97030fbc7674b7d81560a848b54ac5958a37525bbcdb724563362411c05d10452dae494948723112da614280de95ff287457f8d58891f123c50c4b2b98fe325c1488c5e895716141f1838709550c9e9168326964f2c9c71a842d19212c9e213842919292c6e58d8e42963f04e404e4b1d98de325c1478c7e96072c0c71d4b0789f245ea18ecb0706392c6e6b7828f1b712c1e5838227045a31ba584ccf5051e33ea583cd6f192a08946cd4b059c7635b414c8cd8960736dc1478d6c95ff08946414af982821bba562c11719f9290e5628a4295ef21cc5594af58b4a1d72578d08b039d2b16090811b19b117162e2850893e727cc649811918c92b0e1c186670659135e26b826a89ef00fc94b40cf8d12033627b855a8003033400080ce9457042c5158ef6956319c40764a4b835a3002523cb6d21e1290e62f811f192528ae031810a9453312461d84d11815000e3b28002944f0a547214a23944631bc11a8d6e944708c41178c94943b42b4117822318f112ae1f084aa880710742014a17883a10a4a468e3693e7048408a8d0893e3079c229946293df00ec09c94868073167401c822500aa10a49d1925c93db014c08b80f493cf11142f549a7804e0284a32937d019126962d582a9194925ce050811312e5267e724863d1ca525ce213846f0b1e493a4a2c5a921b524e62889312925b00ec9964907a8362ad2469c8d307260e6c5544311850a0c42469ca9d07422ad2455c94b146601fc4ff40f1873203c2439c6711169219e07688178a3229a2407c67125ed1fee8cb8b81013d1fc61cb8974872b1fc45ee839517851fc61ce83a317611f8e3f189930c2a2b0a3f1c61322611f760cf87e28faf15c42bf861e8c0f181c35a47bd800a153c2a88bda836f152c7eb87dd0fae1d0441581b70a6a283a092c5510c22030409247b7861635123bdc61519b91bc60b5849f26791b1e23187f70ace29fa32fccd11ac60a346d8417599a2358c14c8e1682bf197c0af817516da1b1a32fc6f102ea057c002865f1a6e056c5b68b988de3057c0ba81591a6e197e5b6816e89af00ec872417582ea057c37481d70dd21edc32f816f01da14442a5815b0f7a135a32fc6e9050a146460a865f06e642bc37883d703691bc614286e90cbe0dcc8578285182a14641eb86f11e7a13ac9da877a8cbf0a1460a8519271a3c94999865f0cc21a6c8fd8f3d240e0f4c1e682b906351ef617a8bbe8f6f05643db816f240634b23dbc285182a1ba40eb87b70c4603941eb8f3c89af270c4cf84d713391aee9f888ee836b0a140da41af8ae24dc20afc15f02ea1aec0d7479d897a390235dc6bb0f3a288434f819703ae22fc4a3479d8f7a0a140eb80e528fe188c3ce8cdc8f7b065c4338b6d0f6f14641428c1503ae0f541eb86f123a226a2378c2852666443434d91fb1e791aee35d86f101d91e763098615148d1bc60ea89e70f6e27d235dc1d70d7607544fa87fb12851aee35d81d513cd1aee0eb86bb03aa250a35dc1d5017e146427391eb098e27d434f8ac50f0a19cc41b81510f5642dc18b942913d227c43588ac0835f057c0d780050f3a286233cc6130c2a2f6a0d7c15f035e05d2319c005017e03144d845619ae6337c1468dbc836b3cf427593f11dc106be00289eb000a286451d85510d3e) (q (ReplayFast.packedGroup 6 0x451418988890bb22dd411492a4911321c41d3812325fa15648a28313060617240ea835f1b8e23541d2897b1bca222246ac3a70606048c4e48ff71113176407692a51b960ce410a875d261121c61af81d502460c0c2e48871110f0bec36648719286255c7cb89548b930ea437383d884df2584137896c86bf21440ea835f2682048c42881d506060d7c43889df1396251434f83a5224a3edc7ba89d3032a03ac1d3827522f20f6461082e305ba1ac42ac85c9287a01a2438d34113c10d7e181895912d625b4766894102f6454c892869f06be3a444b048518246214242ec17b0e8e3ee40c5479793161e5c4c6485990b2145c42e8813200921767698f7d233242244be4683945e1a0c52848518dce523a093c4bd024d048e0eb812286cb2ea48c14123a3ca048a11bc8710ed5048e091885d046e07541b2817f10a22b84619876b01da21c60a8938d0cd6134a428c36502460e7c428885c86cb075409182371d0a278a091c85d046e048c5a58365169a3e5c0ea8ad686cb048c11b885d0dce075456b898113fa06041b28b3501da22541f28181203a27e45a3485da3ca08dc0918a6d14ee07544e6851717d6294a137c94125e6256211bc30304de08dc091885910ba0f5443883a105f62a62438ca5102fe4b043958ed321da0754596485da68228ba42cc9c912aa31544d5484d9d0a27da137c92b04dd1e3e10280090a3221623c5ca3113d109be091878b046e057c13783d503aa0f1c3c7885d109a250a42ec123253638c23c7c1990246255c4be8f870ed643b494d80ed02a21d149c687390f1e0d24438485995da34a2426c3a11f8205fc8b28a591ba11d8662a894284df26b40ea8e80846f08840ea86e7075a0d94137884d13ea25ec46a88d702fe4b0422c8731040e1d8411b821513f2509a426c1230f16075437383ad04de213442c82210bb20bec1cf8de313f217aa42cc955073e21468d391e301d921364d58a2f161601ec0cb85171d2a423407590df178d09be373822106ca07543c5812304de2e1c42682fb1bbd21361d686e703aa21444a1884d1bca11643b580ed0cfe3efa137c8590d461e2c1108365073e43b45f8874501da1ce43c78f9f10e20544137485982461e2c42c93530dce0eb411088871112176417d84591bf615b47848b6d145a380a42cc2210dce0d941d6894910b221740bd8b3508b2417c07689a307ea22526f2c9430bb2418a5f8c5d9101d2e1e4f4934112e92b0e4f089cb22e22742465c9d3170e2a323c5c3030f151f3e56183548f17048c1ea81d50f9e1e2c6ef89450a2e232c5f5c39f033e443c210866b0ce205449c680ec95330f1c6f24a59907208ac813494585f62502470caa720e62aa2465c2fb12b11f3e4e9896126a629623c5c96b2682277a3accad10f162a62343c3a10eb117ce3e786868be303fc02b88e08247075c1818275074e0e1474f833b055e3a3c72a8123056217c4053831f0be617e4465810102122fac99b863a91973a3c4658e9f128a03b41818275074e0e1419d82af01722fc453b8ae118ae28125f8ce8f0246232c74f894501da0c0c13a83a7070a0cec158860d0a923a847538ff714f1232e0eb88ca93134c6c8cd48cb874e09d41c283031d1e048c74f831f06760abc15885f1014e04ac2f982d9257517ce13a85f326124cdc5f592808dc3409474990928d17143c46545f185c60b742e485f900d64a0c31d8ea30be1048e1d382750606395474781d50d5e1b9c54b8123217a1b844c4836500ae1a2c317838717e23a5c3604ea1940a3a845034ed581da05bc88f4ecd92b20e944b648ff8352006447f4eb78ae20ca2753c30304ea251419d80ed056215243068ea18d3e19c496f8a0a9d3f3a3c1b246f1807a1bc24c4c01d0022002400c89889d2f17c494193849bf70f541e88dfa928b0c0c4a24e8f878e063c1b08e8e9d233dd410a80eb074e5022747d1d322893a2e8e88eff239d34a69bb8e5891933e4448f447b9192198423d494584ea34a419f833d06763e9427482b1055e146c4a249899d762622255cebb0d5e12ac68f88809d0f19f495044ab80ae03fc2554a319f2e28c2742c39f0eb13a067cb89748993004c2644e71874e4bf2731c59f0561049e17d81269677490437244ab8ae612aa447c03f007a0d5a185c3a706160d4c97c835706420c7c10088811676021c10c888f05ca0b742de913c8e3f1c7c70e4def84120d5a495c2fb1255199631e8dee8cbb398c32e868f0cca0d42731c579170a48b271ac3d521d1298e531821520d923fe13d88fe9c5b0d549c483529a5f0d9c1ab43bf87660efa5e1d44f057e1fca495c3d11255298e0bf92fa87471544697439d873a0e8a363c0a91785119623286c6934f043c4d3450d8a1a40aa0c2c91b030924b60768a6289ef08fc27b412b825624b24f7c25b13dd2516241894489e30f742784c0d803230322e9c32f0ba505262668148969312f45a441018212015c0804e27840a0d5c02182ae8d671acc89d47d382a21f4a702c309237536f65338005163135660028aa8945b19c45164be997d200145684d3f9a4a37a42688dfe871f07a40f3838f11f51d8e3b1881e8fa73e5463044d3a292313a0e1c54d038511c639b87d3104a134c35f8471217534de4b5896112be3dbc4ac4d3196662a7a697c6a303321f421dcc0c307711aa634f86a9154d) (ReplayFast.packedGroup 6 0x171659f8e488b7737cc7008e6f0c9e39aa26bc4b11bd637d431f8df6896312c432486431bf912c63328dec893f353c323864d1cd9125e322864f1cd111ee23d81110232334a23dcd05023e32aa21fcde71a4613446fc44218262246c3f5437383820b8a1b8cf3d1e621a5a1aeced919d10c362d28ed085b30afc15e86ac84df393c5c78d7684cb0e841cf8a6683ff18a48ae41c181fe239a0cfc85d233100660eb8018824747b48df82b68033075400c826516da2144091401984ca07040ff81fb00320c3437385590d06048c263835d06be1e3c33f82d920120dc2091c0190d0603b40cf81c103fe07ec09190dd206e1bfc335881f06ae414491385d10ec24aaa0cfc01904ca2a9c0e081ff03f6048c4ef851702fe09bc90c81d5072229940cf928f08421d1c0a88787165e0d3a137c01913be099455381c103fe07ec18681230dce2b448b2916d0ba219ac95588b90ec107fe13781ff00320704186812306e628845c98601073e469c4334373887e0dcc1ec839103aa27d4585815902fe3a0a21fc18106e60f641c891290e8e3ee4a419115145d0dce373815e84df00640ff8aa710a21d620fec1590a2e1b8200cc01916da075413281fd00320d7433581c10a3207ec186878f06be2c8c16c81510dce131c1b8826f1cbe40243c5426fa01209ba1b8c1fb061a048c43f936125724d0a1aec1c1061a1e3c09181fb245e48b41ae85791d9e21fa16cc4c703f6048c1a792cb238e052c9b0887e84df30944f0401983820c34091826f07b207f40ea80ed04ca214400c815106e219ac16c903706e50b662a482d886e307ec3f48e27007a20fa00cc1fb259623d4258801900164d7c24b426f83aa099407686e704de05441b88ff706e726d43c5437184de09940a886e701da15241b8866b05b30b640bf8f5685b3278416c87d486e309940fe826f244e13642ac8123038207ec1a88761245a50bc955857126c207f413285ba84df09940fe8123038207ec373865d0ab236540768549061a0d3c1ab92cb11ea4a8ca17866b265211ec009800b029a052c9a791750a1201bc04b854501721024209845504de1eac3c5815b02fe1be2137c549098609bc1b8837311c21a8c21f8a6114ce12dc86c443f8aae1f7494743738986272c4e9850f17c10dc683282d993960e7c4e941fd83fa048c70e42699a3635ac2688d7483fb09940e0830d02461b9c1b8851903aa0f3c26b826906be07f421f8373093e038448f82d8887f0d7c28c8317271a4c6c997872d05b30acc5218ba305aa09644dd426989ae146426385c906e61c6c26c924b087e2dbc1349111265e4d2c4608ec884d31464521922f0b8a120c1348e1705b23754318c6491bad10fe26b84c709c24444999932f26963fac75a810b0c760b8c1368ba3054a26ec21f89f3271d172626b8519062e4e3495b91c724924d2c67d82691b8a0b664f982d91486120c4dd437181da1a140ea837101da3b544658f4515850dc60af837089af057c69b435f8a320d7c0048d2884cb07fc0e081fb061a048c13284d70a321e3c43f8afb0b7e170c676826289af07040fd830d0246172495588b909ae2dbc95191748b9307ec258909b06064fbc3a44265838207ec186851d04ca1e3c1af89f909c20fbc1e788cc86bf20344648e5884cb07040fd830d024609949558091074e09d48a28d110e79099609184b1074e45145ad874883ff0704186812304ca0e9c1af863104ea451447f8559288a474c2e486cd03fe07f43cb80e105663bbc98d91ac8f2f3b8c24282ad21ed1b3626b82ae8b9317240ff8e628b93178c2bc94450652052c9b045c5898e475c9c6833926c2004c26c426583aa048c0e0830d0b9214741d38e55228a23fca2288450fea09940ff81fd0d9a1e5c011821b082a052c2e293088d9b0f841ef844884cb45148e9816f0d0a23fc13a826504d6266c15882af0436349c30d86cc908b45148e9816f0d0a23fc13a85df0bc221144cd82b1055e1b344c480e08d9b101c30c80dd0d9a445c9c5879700de23c483288848d9b015c31d879704324c221b8c6cd06e121162ef9145288a23fc13a851d03fa0964120885925a24c2416e841310991b364e888450d9921662f085df228a511447f82750a3a07f412c824126120b74426911727160f7c3cb484d8c7628ac2bf91f8908b0e9452b47f581164c623cbc8ff04fb114c782802307120c8c13e4761838207ec091835706a2223c5b7835d1a211b3684488390fca3ee43c38a628d0f20ac0a887e5108916ee0e081fb02460d5c0a8908101da05a41aec1c103f60c34091922d09c24c6c2dd430386ae051c1a841c183820d744288b6514ee048c0ea8a0515c2145c1d28ad327fe1fd45a041c186ba07540e088510f2e1a1c091817f06061d8457181571412428c56a80ed15b614643c7942523221b3456e476182460d7434381d5038221443cb830302fe3e5c46890a31fee2d74076851d284a1e3c5b088ed0d9b030425d8e231192334a0e0c1d506ba256c529885114f21a7c1d28f75224a07040758a6d14e618c413a8303074e0b7403584a48d0f0d740ea89cd13c621447cb8a0686bf048c738435d910e1a1c428835d03aa0d7c42c929b12fa1d844ba468790a20d740ea835f0d061e2c343884c86bb21c41d3914506262224366807b02fe4b045ba872b04560d72444c871074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c2007c00f033909f6007827c8cab003c39a430b801e0c2a316c00f23ed189600789f08c47003ca0e460b801e2bc2208c00f0821178e007860a8b17003c49e4589801e2b3a2c3c00f1581161600786688b03003c3d0457b801e1ffa2b9c00f16bd1496007877e8207003c0814459801e1162291c00f2211139e007908a89cb003c44044ab801e42aa24ac00f25ad11ee007924288a7003c78243e3801e45321f0c00f0c590f7e0078ff287a7003c59b43cd801e3eaa1e4c00f08a5068e00781a2878b003c75743c1801e162a011c00f00450eb634f867125be1cca1b6cc930c8632521afc57527c50d366b78a271bad09d613a80b486030cbc0af42d983220afc79e42b59622001452f4063801e14040318f051d86008a159c00f0a1250740e58eaa85634764274416b8c2605aa0f6c6150c262f020b5c6151641038e27c910480af363c6f487ed1be9008600288a6802f0c0405a400d802e197400b81e3003e00340f4816b0f8d00760f381e30a4613ac05a401b85621a5c05a4017803202d400b81e703d2038c2c181e30aea006c00e802100ae3584147861f25b5006e0f381e3003202d434b80170b0e476400d40e3802e006405a858703ce078c0f481ed0d2e038c1e491d9135107b61e680e3803202d40f381e31aee37046a28287078a1c7a00ec01d03ce07a41c28019016a078c0f2830711b607b49078d68803b079c0f48385003202d40f18daf1ac200740f6830711b5015e010836d1c1e0f4c718402183ce07a46d883d30f2500760f181e91ab9006ea0b86f4802f005c8f08019016a160c0f3857503d223cc30f861325b5005e00c80b503ce078c00b83cd0792316200bc017003202d40f381e30f6d005e72a88e90036230c00b83ad11ee4bcc44140179caa23a442a8019016a079c0f181e9002d006e72a88e910aa006405a81e703c607a41d580179146006c00b80bf2402333a00bc855003202d40f388a3003602fc661400f87c2005c2c0857b0ae618740078c7b0bc6007448a8925123212e42eb86111cc1007600285730af6003c63d85e307c2160430e88bd1166184476588b0801f15cc1f085810c3a003c1ef801d0a324adc91784e71cee0d3401082b506bd005e00b80190b0215cc31292230043003c1ef94a30565005e00c847a801f003c2b9858107c21872007cd51001e0f8c9b1400f81c63544002857300ae3dec4588d5105b2038c002800f0042007400b83c11f4622da16ccb1501c716042b982d9124a006405a847b0c4a24c4486887701c62fe223dc5810ae6187c6a842d985b22ac4a5282d988f616142b98681001e160448683e1123218744358019016a0bd447180e305b237fa1f0c90d00ae003c2c080210b120f842b98d511d46187c00c810103b111ee23585850ae61a042c0861d07c611ec00c88e31c990f8e2b985810c3a015c1ef800f07c6007463d938b1d363dec69e82c905aa4ad40cd8259260911ee49093db12290f060078021003a005c45e8671116d0b6616c82b2860b0c1405a42d9860e083a15ac2d903210ace05a819105b23cf20cdcc39056602d20c8c2b5240e02d2072c4631dda121205ac0b5000a066c2678690816b02d407284e509564a1a05ac0b501cb075c07240b58336130c1e08a850aa6273c05a899303361394072847b139e41cc5458549099e19c42878191113a2a040e990830a3a29545b38f4302f629f43578fe51e720ec479b806f1c3e395c68f833f138a2de453f93cd090911ee0c886230fc638ea1e0c0e503a629544c984e50336273ca308f431516125453e419189ca11ec53e84ab14aa264c072819b139e51845458191092a2a120c8c4e508f629f42558a5501ca273c0bd819b0a1e264c3388faf1fca0644037946115161abc841815114f61524450889d096612bc5408a830a3a0ec479b8d1f16f2174434992d5103e0f943cf844b0782105c78892ed16be44fa255c1d301c911ee072847b03a6295223dc4e51e86273a072c47b12ba0394348447b932619d40cd419d84fe25ba0cdc68301ca066c0e981d509ca00144ae419b8d0603940cd897114aa075c00284e483371a0c0cd84e501ca075c4c9895d29423e5c4ca419b932600144e7819b147e29ea0cdc0050d0605ec44f889b0a320cbc23d8a810f3250c479c807900e651ec3a38e7d033a066c379447b8a4a19fc335800513263d0c53e847b15163a1c072895d113a4f1498a8151238e188c35784aa8a4b00144c98f4314fa11ec5458e870d5e145c072895d113a48bc9c68151009650c43988eb90a4a1e6454083f50c4612ae1d88387149212ac24a886527664882292d22f07ca1abc45080e512ba227456784e1150a2a0420584b31fd111ee9ca9355107219ac7dc8a1327190396072847b09ca001454186230fc612ec71d447b81ca13940028525139e402454040e58a4a11ec4c981d513ca2b9c8048ae90c222954086862315d2039495384bb19cd149623d90a313ca07542728005139d11ee37086cd13263e5c50a851928f61d1c84980eb0d9a264c7cb8197264a2e0c40286ad09ca043485185251d4a3a748f18b7f01ca18a423d86548dc31b3428c89cf27062a2a366c6ad29421392356c1bb021a527a341c0ed09ca0014543449785d2125c24f4665851636c232ec8eb000a228a300c8df000a22622e4c6430c7e36046d382251945) (ReplayFast.packedGroup 6 0x262629c84fd09ea1214243844b08921d64156498181da28e400289dc92f703c450c49719b720a246eb496fa77e00624a8c9510c9e25763228e3c92a325446ea49599b6e2ed46ea49478032084c1b0820e88f70abc00c91ef009a012434180ec86a7114c057847b06a606aa45cc783117121c64a382690b4e0f5c00c86ad06be4efc450888b10e2256474485230f6d25661eb894704d200646a981f912b121c61eb8019055e251c13493bf1aa61a6c2fd88a103f21ab443887b7238e3a244acc949246525463218dda84d3251c0eb801907ae0abc9df8483245e21749f782689293190c3278dda84d30abc52082af003203b420392d3177e0a1c134494787ae006a20cce17052233420dbc4bd096e2adc0db8950820f106408384a4928b2c24686493f977632b249ec5ab0092083a498c019125f075c7d341af835e4c3a495c0190a321a541b081228d2f00641a48697116d24964509372924303c4547491d81da2e6248dc5ff09d5082e105820d00163ada48cc0f102be2a3a48acd450f42311a2bdc2cf00351266510899d09322bf2078c0050af6295c07889d090b31024254452d8a2a14b22bdc00513a2003442c81d312be0bf425d84bd096e4d045c48a9315222a545358a9b0a3a104c752941f0af6072c265850911ab1b4c2ad48598936384a296c1810a59003e0f3800e8d4b03e4702441f8d4a0062091c123083d119623280188ccf199c46a4567825a526a278c1e709e113ae2b38018855f13ac15747e183d219841e0458b8a3a162a3bbc26116d514be26688588a5b1f84297852d0eed1f862aa87e115a50ade79e82b6921b2f3c0028ab691ff307460f828b188923de0388aa491e742cc77448f1863e0d8a477c19b10ce006a470c46111c123b655d800517a512d656384b51571236e1a0877e9157027445588db02b6251c4fd8a1b0ce201fc64d48db8ce234d2455cafd14422f2c4ce4147933626a40b7814723ad1dc63b888aa91ab0e0c30348c3981e311414a8c1e851f3074622828f181d132674e84c9126d20c64618c9311b620c463148c391862352475cc9719060a546374353829a0d4a066c0cd095123a6229838c91cf30a42a2483197222fb2278c5bd09e102f641886b90c92193405e4831905620c43f2879f0d26193c1e148e380b2350a470c8e11a42025a470c05b19f9026e20e809a91bf0f3437248db8232044c62e48c3822e230a46accaf02422f32063c0c718e1224644888d50466355a46bc5bd0b860b7a46ac235112123461e9944e919b00144a046219dda16a431047cd800a27822fbc15b125e1f342fb48cb805607c2464ca8d000a2e2a461cb91195e043c66348c18c0a0a0a45ec5ab0c3d135e2d588b088c7123424385ab08c6187a24fc4d7092e192c24f45cf8b9e0f0245cc7d5090920e66e88cd5051236ca142c8390f0e1b8206fc28501bd1a9e14286a6916f0a145a148b3850a3212458c2851e0d06be14281ae86bf0a141af435d850a4812091c28506b902d609180b486e30a141b8427d84fa02d232ac6550169006600c80b4914f38b405a48a3850a4352450c285138d064e14281928d770a1435d489f850a2e3244ec28524ed1b1e14286c688cb0a1423247d7850a1f5a44dc2852161226614290ae8c4b0a1431247e3850a1f8a446c2851c0d1d263a480b48bc7178c05a45858b0a02d22c0c5810169222e14288ee8e971d2c05a45f18be202d2277c4ef0169222652280b4910f0a14a094885850a2e92441cbd9016922061428da290ff0a1469d4877850a3012438c28523f921ae14294a290cf0a148b54865850a223220fc285083d21761428c0890b30a1460640b3850a02ca42ac2851f41157e142855e90a30a1448e484d9a2e02d20fcc28503f10de61428378908b0a147ad483f850a4d1a406c28511151ffe1428f2a8fef0a1449f47f5850a3ca23f5c28521cd1f761428ca488ff0a1423f47d5850a3c823e4d03f01691f1e14289908f6f0a144e247a1850a45422b3c2850acd1e6614294628d370a1434d4797a89202d23c9d17701691e3e8a280b48f171f2405a4783850a4c5a3bfc28526a11d861429320892b125405a46c18d8202d23acc28525191cf614292948e6b49c405a4733850a442a0dcc2850371109614284248e3f0a1476c46f9850a1fda30cc61901690ab615680b485530aa405a4205840a02d2109c28504250a8615080b4854f0a9c05a42ab855602d2152c2a50169037606e80b485470a8c05a429b853602d214fc29f01690a7614e80b484f309e405a427784ee02d206ac0d5016907ee0fd80b4841b0a14106420f850a083a105c2850415039e14280e685070a1414142b7856e02d230dc61b0169081e10380b4855f0abc05a461f850a187a187c30f0169034606880b481af035c05a427b84f602d237ac1b51cb202d206dc0db01691bce3c186e187360d6a06fcb8d01be114c055838a8d9b01c42eb8ab88d5b307460f8287181d1a9e09c81928d4b0d8434bc18f0d2b0a1460a469183964622332cdc50cca385a341cc4b25a62e741448d1d09a236d233ac66901d9000e7788002864b05341c092cb064919a69698b9d052e34cc71b84d11c99197671d8d6d052a37522c6d28903ed13c630283c0833b4bcc0cb817b0a2e15541d287771cf62b4c8a991a50a5a1a9c352881302a61f8434a86990b1a)) (q (ReplayFast.packedGroup 6 0x76416787f28ac710845e181d889430e2c2a08ebb03223e9c33780de8843513c2f183b10d5e347c21085af0b4e19fc2d085ad09420c2415f813b0ac5128632e82b7003618b41a68137059e31a4475844d04ce10b43668a010c92193c538815b1a4910860e988270ab20ec475d944f28a6178c3578d1f0b26080c1848421026e1284352801b0ae64efa250c203059e1284133921f0672178434b865d0cea18ca34bc8b5073224b233ac6130ce23932319cac9096623b2210c309055e0adc167827f084212822c9c3b1289e18bc2f186af0c660afc09d838b0b2615041bc4633904e15641d8944f0bc61abc68f85f1164618b46978af50b62135c2428a7f067638a2316c16d008600f41048f65055d17c61d886af277e347c1b38d39110222349f78def09c9178e1d88ebb0d5e347c13a878f07160c8429e85e3070e081c31683050be21e4c16e8495043209d41d882dd0c6613e446a4633952e209c2ac80688c5b1abc3a5801903b1178e1d886af0e96006475d85e303b1183e25b84bd179d11ce9df8e3a846f0764082c10510de18cc4b14105820a08dc4dc4105820a1b0c0af8962846f08dc3aa91d3020b041428c8aed08e626e411b86af07661fcc68f800e88e71464361860e820b217c2638473137208dc94f87550766474c449862d0956001c082818488e726c433a89b308e626da33ac6c30d2e19d44d086c312c6217c1808999075e04249e281848d2f14640d689b1135e12e439789b11f8226844db81a50a32184448f8e3a8ceb26e40d68fc1106e1ce47be8963033226dca2e900310dd08de11b89a088e323942384237936e258c0d682371fee21ba11bc1ad136e08dc4b14633936e3fdc0d6462d8cd6258c4d8854f136e06b43088bfc8b2b49f404a455f8c66157a2c9c36705210e761ce926f18f9158e1b3865e8abf258c0618aac89832f144ad448b821212a2140c1e705022342236c6d105cd106647a8684878f1c7c246409d813a1dc464942919c2e0f1c1488db0878f106466041ed9c3a0f441e3416b83da0e7c0b543c79c3a0064245892b031e20341e390f10d2e11b433a83c71261122e1e3846d182e24c415b43c788da38740ea848b078e130460b80b913f200645b680ed031e17ac1a68c6b1d7a315c50044c1808a251a245c9f908da387400c8c17056e066c4958ee3031e122c232833b04150f1e2368e1d0032156c27a84f907a20f1c98086df0a8646dc77c85b10ec2006a236ce1d003225bc26087d703ae0f1c23685a90b564ed4901855b09f24c0436f853f090e217419684c5a7de0d52260ce1d0b4e11b600c83c706be22c431644599ba6320c6eb87ed1b110f76490897b01e240dc5cc43a98c0a17e400d435d9176001449142738a3247443308edb062d06e60d6800518b625aa0d6c1ad0372255c37389550032184c4fc8e4f129a249490841b9919a252c00c89550c2606e4466894b104a3b4c0ea89412086250a0dcc955288e15444a041ad919a252a0bcc05b004505860b08861000a21220b0c87502c221e442185551092006426283dd02f21f7c41241619086212428b81d5109e06042ab86e710820f6c26283dd0fbe2f842cb872b10b621bc7b190250752146442b8151043e116203acc3100ea0a9c02287f500ea0a9c1278045041e15bc1ae833b02c222cc60e880d2526240426381711dc628a46168c0b1886301c0a08c3b02e62c7c5ff417387b600dc016948b0f45058629e853b251501d603a84c7099a06b40b98160835b132c263918682c3093c03a81ad03720aa203ac24f098e05c4771832f068e0cec1a481ad0552058460e8075000a312461d8a29180230b4605855f0b3203b45aa80c502822f44040872682c316ac154820f001214f429d883f05760e2203ac5ab041e009426381711dc6077c61d8a29180230b4605855f07b62ae453a80a3028201d40408160835b131c0b88ee30a72122c2c9417184e630c40b882570e3e165460f84c704e630c40b88257009a3b1c1a381ad080e13042de827304ae16c42f241ad84e61c7c2ca8b9e82e309cc61884fd09ea05c438f825508a105c61398c31098e158c2ca82550ffa05c42368c29189a06b43268c03080e314a236c4c704e609542ca87fd02e211b4371864b0c9e3142371cc270c9230aa2cac4c721e214e427e84f50dc60a9c244456389fa13d4228446d880e2e7a139c2730092360a176c2410e7909ce4c6827305da269460f42ed84e60bb42d7846d0fba307a236c27305da16bc20e8c3b183e311415391ab180230743a180a31df909ce4c582ed068610740f1898d0e0e30743d68d8704e6302c61d8c07188a30fc01b8595167211b4899876884e7078c6c381df055a15ac3ac823f181630ec6218c2d180e306c01b83db028202942b182728f5b292c4c5470793160ba44d18b9e85db1c1c1768c488e0f26444c484fd09ea2404153844f02723e9a176cc1f1876264420e8c0b1452249c01b87ad0e0e0bb40f184cd09fa13d422584490eb22652176c4c710de268c0228989083a264c47f88a305da16ac3f58c071b4a0b8427b8bfe9327262c263801903f6264a4d1c98924792656044849493270bec17e8b54932313d427e844b131626444d28b9e932326242c9c4c7145202c462285931801262e27e84f51316263627a84fd0895262ea0a8448851330746008289183d) (ReplayFast.packedGroup 6 0x6410987a103522a2423d426f83ae006413786950b5616bc18183d701da05bc0d44303803209bc34a816f03da09bc2d785ab0b4a00643ea86950ade15b40eb81d501da0c9c1818fa6864f0064137869501da16bc2d587d5182e19a2181d05b13f218ec73986770ce21262137c26f12de169c2cf85a9276a0c0c9018e1c8607075c00c800d07ae156401b83cf07aa07544d4887101da05bc1818269090e21740c98e3516f20c9a137c1d7003209bc1eb8037079e006c194c26901bd09be00c81d704de3e9c1a085a3263a21742b8832908ca12121a0c34116da1a121a0c0190b6609bc0eb8019008e0dc4759931c864f2cfc455843f05ea257a192d1d30f1d0c2e45982bf056d0ac618f80228527089c6c7426994fe1be20f4c1e90c9a18c20f4ce390c9637520e8c4971bb106de4b88cda83531f54334804510ce3e9c05688b8829b09a40a68037035201140f480a9004600642a181b711b61a842b58da9113e074418581aa84d306a400c803712de06dc46d8a41090616ac0768a29111506a60d48019006e09a41eb88bd0fae2a242fd82890a1a05341bd832c835300dc1eb801904d201344b788bd09ae1f5c4508a890bf60a24286814d065a06a40d281ed00320f5c14481e90d1e075c2c3855914560b8a134c03704d223641a08019036e0f5c0768a890d0509a600c87d7006e00648cd8782836f10943308343230e1f54158403787ae00640db8037055e0adc2ff869a81d319243278dd8806f006449783cf036e19841eb801908d603a400d88c3015609a41c1838108fe177401b85a109e21f842e085c30d120b94096889f03aa042a01bc01907ae197400d80ab069a075c44c864f1ba6163c01b426987ae03a400d80ab0032230c1ea81b70df23b6c3cc83250a8903a613480e910e109a600c8269036e0f3c00c93110d3509a643885430a7a0e0405941b78526006419388a112de075c0f683d704d217fc333861f10aa21dc1c094451fd606dc758895124610c0e0558b708527006419388a10fae25bc0f683d707aa0d5c18181d50ab209a42ff861f10aa4fc42d487e9244e4fbc4478293090e1134230868f28a113a62748e4c864f0f541934337866e35c2274cd75052a3772193c3d700360c9c1c08383056e02ac00c84e903ae2262274c3d70032230c15b899b06ae11fc27480ed03ae3e9c32e905b0cea267425b8ba6864f0f5c00d82b7003222cc2bf83268ae713f426585ce8a1b1dd431043b99916320463643ad84b60c42077c0ef03db1b9c0f640ef8b26075c554801907722a9c1d684c701de2a7c8e384e107de109444d88710fae143405940ef92c2006417a851301de175c25e8aa3284215cc87a880487732db41dc459383ae00644b78aa124163e9c3bd45738cd625844e98b6d07ae15cc2708a9f11c228422b9c961003225bc5508fa726910ee60eb896100322a9c1d6896f15423e9c1dc83d726910eb6076801915522a9c35485490ce2184c1d686b7153e20947be90b7103250fc551442f8bae144c21745218a42066465045219742296a248c25d06210d8e02285a5042509064bc828083fb0f4c37241778482382a007c1a5075e347c007838a82b305dc564855317362acc51d81590a2e15cc0e98b17126640940fe85210e560d8c3ef84911c2515ce56489b7096e253a0bbcab30ae605dc5db4573956647240028b9b02be060c0028a3b02b22c5c1ae8517207224cc5f287bd0b1207620bbc00514762e6c0cc857302ee2c5a2b9c005173628ec0af818303a604148ad8be5098e15cc7f581c71d4a327a2b9c519000a2f6c3969118806f109c24f864905aa0b3c6928d011abe363c01b822700b216dc9d182168ac7191c725423d89ce040a105c23d0415152e1a583628a1b17ec35a44b5986a3d4428644a185ea0bcc11b431b83c6079c00d41b79f4e11fc78b85b280af35d46df8da119361b2c67040258762513c54b862f1d76015c52687e1070a0b3c01283490635009641383b11d76015c5248559289e2a5c3178a4d0fc20e1415f9453059e132c449875514fe19ac2f187d71d0e1abc68f865d243e0adc06f813711d600941f2804721f21ea434b85d1036e152c96a41b7836e2acc210c54925a906de1cc80bd162d009606f810d056e19743578485110e00940fc81b708420bcc22ccaad095e2aba210c00500e240dc51b84af146906de1978dd31abe363c2148225036d07e633c80050fc506de6af8d8f0b3a01542c640df856e0dc432b8fa680af513c41385e307623aec35785590842158c0db8057277e135c3fb81f90b5211ac22c80df008634ba22cc845055e0a4c167845910464af46974057a89e10842f181b70ac6209c2ac83b11d76514c3578a9700ae08242d885af01be12342f84057908a0dc4250865d056e46fc0238043059e3e9c01d846b11d612d402b8f0925a5015e1a6864900ad12d64378071096e2b1a0dbc5630842209c2ac83b11d7615c4a27862f28a6178c3578d1f040615cc1b884a10cba0adc00491bf008e010c16780b91f4e00ec2c5826703b2168431981b710de01c425a41b78c2634fc0db82f3020915ce10185e30ac61084413855907623aec2b8944f0c5e1abc68f93bf0fee07e42d493f10ae60abc9188487059e09fc2a0858b2532076436685931baa0bcc17a81048b27193c96945739d761abc06f803b04ce))) (q (q (ReplayFast.packedGroup 6 0xbe11080cb03b500a6065820a804f00ac68682210006032c6ec80271c2e00bc64b8053022a08d411781611c860a8427785a51ece36ec19d8d3303be02943b38e0900520cda017c003004e01146ec82210c52032c27b8d9d0456390c1fe8594804f385c0018027192e00fc0158d0d1bb233740888221019600c400c80f304224d6c19d8d331c1200bc0028236805f05040f0802f022205840508f0d0e1a1bbc028c051012903ce00186290b4a0742018c90b19ba376411080cb113a203438f82eb110a19a443793d30712157a013c02b1a1a376466e8111033608840018053046a08a40138e171c8636742d285c305963d9c018912f041d00c669982210056343466e80a10006078c314801904ea09e41e0803106760d92018ce2f0196058470481e102821bb438980f303760e745068fa88057000c0188c9702ba00ac6ec8383033500ae00182210056385c5988003058236742bc82c51c5e0d64704833b23363b1a015c031192e390c116802a866f2be43b4415d8442032c0ae8dd90417076c153415d844208d41148e431ace3672042c15502720a9a018c0030442032c01f932c805b00b42a3815d0109000e01886290006325c70b83dd04b626ec6b889531a6600d40658155075a31141058e370b3a0af40c8803b0a521ddc20e8f091c9a0cdc3ab892680570b046ce40038a3e385c1f6843f1bb200c46b882c11b3a000c15e8dba8007089400c802b00061d3c0f8832f06d10fb621f8dd90507147c0658e1704ba076a018c3dd1c760fb464b803105060a743218e43049a18a40658c4505ce385c4f78929275e51dc816428387da325c065828287db00c468680cb02aa0fb47d38d0d0c52032c71d84a7022e124c4d9800512cd0fb614e8dbb014a1d9c3b687171c760ee624989ec806335c415b803103210cce38b8b6301e50a0e0aa81dd875a385a0edc31102ab0f5c72740318c5200c44dd40c98992261a018c1dd192e032c6868cdd1c76044c0b0849303ce00c405081db0c52097c15c8d9d00b203d470b87150e261e9c377870b041638dc246846f137a0fb406484c902aa00f4699420b888a4eba0eecd0d1c76337408980a11c76082c11281dc841734346a381dd857236720b9c42908de103ca3240cb866605cc1dc8d0d08ca032c0c883330572367415f8e4b1ae23374050810d044a351c71d40cb9c76077464b81d70196119466e83330772343418283090e3e38dc246846f08522d4400289a683bb04f419940cb8666032c0b9c13d192d032e11083b91a1a119466e80a10666014c01381731c8616940658dbb05360ae415f871f0f8e083c6ce8e4b1c6e002402481dd0b720f6c6998e17116e0cec7268e090b32050432d8fcb0dee17bc3be8dab0505032e0b98e430b4a119466e80270772343402982210142043470b8f671a66082c26784691c9a134471b87fd21e20cec2358e0902821c7c0ef80ca88d30d242f9420b84160c14199420b82e6390c2d282211c2e3d9c69981df08ca337401383b91a1a014c05083330e3e1f1c45b8e37065e0cec72683db1c12050437587230f4651c4040892682e708841dc8d0d066608b470b8d9d057236ec0b983048197032c38687090dde1d942b441738e3e22dc4068e371c9a34cc26881730282382419d820a88cb04ec199cdd90666392c21fc6471c750ff639e82a086670ccc6ce843f02ee0ff221fc3330af63672212c2571c2d0cce1fe83b9066604fc15b825915e90cce71d83fd077234346ec810d026e325c114833301b6285c2128d71054216946dd85650e0236940148d331ece385a212c22900b200ac04187010e063bc43a88862866738ec212801b05a638bc09b8c971ae200ac1d48dd904520ff42de83b91a1a0164086843f01061c0477892610aba0d642c68e0908ca0cbc1998e4c88cb16843f043339ae200ac2cd858d066e0ccc6998f151c1110fe20e84291d9e38da212c3fd10fe385a1fece431bb2193c71d43dd9c760f463238dd8877304d4096819b1c76376416a8562871f19c42a492c6845f08d41178e430e7a35c21c1c22907050e2672783d51c2d0e0e1668d9c84130014357836b03b204141d981a50fe63a641c7855907020efc44985450c120e0c8e4820908d10e0e00288b502b24b74247920307ba05bc2e942098eaa0c8474c8559000a0dac1c787f3034a0ecc35791c9152e009400786b30782141c27f850304120ff45b982bd07063c5c01d865d0896183a1c1c48d24124dfc30743818fe61d540d283b30d5e131c8e988930a8a347c304823d23922bb4234437b815602a43568f1686e3132c35681e70bfe0f021a6c4ff0ae50d064fc80190bd6392464e8984864f168431287e1071109be44883b884d31dd4a0641798076029c0bc413982720c42108c2550421031e01880c6842737546538dda841b15d42c1861d063506a605f8cdc831f063c13780190d2a037c5b6818e81bf075c00c83d7079e037a0c7c26f003205bc0d48269041a063c1838914831f1a141378019041a063c10980090f421f54076830700320f6448d866884d306a434289f904d20f440a383070bd61712134c68503aa075c00c826906e20adc27480070076011c7d3905b24b22b144e14269835209bc00c8d45060600620d4c16f01da09bc0eb801907ae0f3c34281a901bf21c401b826901be0c0e2ff861e8353) (ReplayFast.packedGroup 6 0x6645198f8709a61daca268bd082a700240dd8b0f03a6002455589af17a606ec587861300061f5c0a98b9502be476433991c90c1e38fa0a9c00917a62aac3098a33006a208404ecb6d17a100d60048a33155600d45e88ff717a500d600481bb161e074c2ac8aab122200d45d7838102f100d60048a33006a1d345ea4035801206644d78a331226243c8e48bd30c1e05542a886a328ba310404e8c3d117e1f440fd845d08be35b43b584d30fbe166c01a81530cda10320ddc00914662aac0cb8bd30aa2476c5e881bb0cd61f4c9c641bb80122aac51981bb175e2f4c8ed8bd10a323f0c5ca81d117aa51ec41593c70bc507460048f9717a506ee0048a3315562f4c93c881717a1063e1cd817f0de506067bc817f050905ae004815502d629740028ab903022af4315868a8303002400293d9153e1fcc13a81d317de32ca0b5c16b000a275a0b5c00902d629720bcc0090dd105ae00481d3214a32ca0aac00912190536a3d87be8197002406586c30dd227e4004814d000a05544c18b4f097a17ac9d38e3882ab00240a6800502aa074c56c41558012032c0a680050d8627fc46e83010339032e004814d000a05545a880cb169e4e9c2f584b91c71032e004814d000a032c59e816b001200140e989ff15b23f0c5ab416b80120534002815516a2260c2988b56819700240a6800516ae00240a6800502aa2d440b5851d13fe05e428880ca82f300240a6800516b21abc4ff816b278a14740aa8b51001e2b640cb947b0e764f542f1416b80120534002817916a90556004814d000a2d640aa816b030201c20c3c0090412178a0c0c009000a2d5c0bccff713fd05ae004814d000a2d5c0b5851d0c02131c8e383ef09c224141a29061168a1d54357902303b20224292416b8012001459e815713fd0556004814d000a2d645a793a70bd605544c184bd1c71055600485eb029a00149d38b4f28862bac5a9414d801229dc537814d0dd229e434f839b18e627e4538414d801229bc53b814d14a60554065839301de0ed47074155801205345298a6f0fe60d9c0e9895b0fe2472413a8a73062212dc6e4414d801229bc1cc8181147e03c459985270bc629b2077c00906cd03b66ea8c830852374a06fc03b007e0ada067c0271b1208c46a54075801209241b34049801212dc55740458fc20f1201bc397106500260eb800880334fc418140098032002402283d5006e0f5c1e7818f01be0d442d3832910e1011670e818f06c20d02004c019008a1c7c004856b10ce3e9c056848480130064022871f10d603b4024807507ae002203ac71f033624f43db86828013012400c804503aa0f2c706896f0b56135c45080cf041e001c004810b28d101260ea8019008a1c7c4358a8902f2012403a80ef0b4a14cc2f585bf0b82083c28e8509000e061a077c04500321c7c4358a8902f2012415f899f0005012607680190e3e05340aa8669009248a4107856f01dd055600c85af2652083c00480ee829b1c7c40688b70cd103be0cd84eb07b101160778307008a107c4b78d39003101160778045074e0f3c4fc818f04020c1c00c8b6d21ee1be462340ef808a0e9c0c7820104060f3c1d580190d8e219c7d380ad13f22db4202855b090a13d44454045808a44dc0c7404580320f5c1ea80ef008a21445be801905c6135c33240ef83da00640ea814d01de1be4544848902aa00640b5838881df05340ea83d507ae006441c8cd1003203bc05f929b12fa0e844ba414d87ae05e40cd814d070905e61ea83d700322a2469c4161917a2a242fd85fd051215120aec6130005055600c838914060a5c66a40ef84ca03ba08cc1a5075e0e2a08acd8d0ac2190c57f40f387d6045c49f40e9927e0fac4d38493198632f405288e281972d140028a6c8193000c70a86491c25021663a85c915bd014632480028063006406d81d8805f006400b809c804f48946eb82231add000e0658389004e08dc0658027071201447178e3b000a00c44ad8003010a005c1cc802e810b03a400d84251c85000e06580031c96009c1c482bf1bb20bcc13a81b9199901461c480031c96362c72740318062006401380cb046e0be400186528063088406582ef03b63762017c0031c96032c1648d0d057e36ec1618d9d0622088401388530b6e390c2488e16805701140154027804e376471d811f19ba04646868121192e0c6c0bc803b019621748f9846b05f603a425e8e43218a04ac22282591c6e07d46b8402b85aa006a013c155004e325c0018e4b0592343408b8e3a8053093c18882a6804f009c00b83671c2d009e06581dc800738ec1e882831c76000c065802f19ba00c4013811d192e016c7798e16804f000c0148c970032009c06583dd04a21302014ce3b005636741e88003053600a46dd402b806200ac1608dd8805700c401782e9005500c60178cdd1c76009c00186290196343405084930226238c6ce8031192e014ca378dbb05360f42018c1e3007e08fc064402f9c76000c15383d080570b340cd4029804e000c153837f01463372013c0270056343400182210052021466e802f022638ea017c2210196009c0aa831100563434001829b1b7600bca3784931c7500be0018221019600a401f80508053009c001802f00520a6c6dd40298006009c110802b1a1a00a40178019192e33740878053019602943b383330ed9)) (q (ReplayFast.packedGroup 6 0xd4a231c55d277e118c15745438a86222a0dbc55d055e06dc4ac84d70c9e084a2aec5470422152e2d483028a8f17fc42a452d9c82191c7294529948602ea293c10d1f4d14964fc8034819f320c0678dd68523064412782908a43429c28fc2b70b4e06e2029cc891a06014c6818db10ef23862288c5250c9a147a114c13b019604dc288800303d2148409d80cb026e14440bb8af50006032c2928527193208a46ed45278c7e000a292c5251ba9148609d80cb026e1444001801b143a0b3c290864d0a4b190471e45218276032c09b85110036287416780031baa147e31f8dda8a2315ac50e8f2d144514362148d6a89ff0d9c3088364827304e41534413981e2ffc1128c1a881f319467c822519e908a61148d9e819f10ac6e94027804e033c6cd440d9c22384c2138e14873737546eb84271ba5061e0c381d9005e147405d839b077a0014269832b06c90ef60cc83fd000a0ef440488b4877b0664211800506d2189c8ca439b800a0d0429881d6863303bc0fd849a846f0ed415e82bf22ad06e615b9339055d06b67b580348117022c01a4181855212320aac413006902ee11b80bb0372103a05dc1ad017600140aa896d09fe0c644b54155800a0e6c7b9869f12d502ee40f879f02aa21bc05d93c10819055640f879f099e0ef41e18155073210320aac00505e609d440a8f6910263df43f9874b12da1a744b581550d8902ee0c0840f017606b20c0c1a5000a211c1d781ad070225b44b5850d03021e3a286c519000a25ac35d815c870314641c044ff8176103c00288470a320e040ec44f789d239f227ac51d006913be16a82c9055d13ae1c5800514c113a6a3d874689ab0f4c52644d393b200141b3439d959600141ce423f847e15341fe833289930984077445f916a13245f984d287cf0c1c1b083d508be056c1f387f889a719c401444c983b60da42f6836480534b5489083e706ce056c1994009801200a209cc0090271130600489188943002429041598012056224ec009094107e600481f8893300242a544978012183a012c009004911660048458892300244bd4237801208da1aec00906b9123e00488f0890b0024490447f80122fa215ac009056911ee0048af688d3002446444658012229a22fc0091b7911760048906887f0024564442f80122c5a212c009091d107e0048b0c881f0024666440d801225da1fec0090f790fb600488d2872b00241ca43dd80121f621ecc0090cf10f5e004849c83e700240f943d5801227021e8c00925b90f3e00488ac8623002418841d9801207621e5c00917b90f160048bd6876f00245cb43ad80122c421d5c009122d0e9e0048aae874300245ef439d80122f8a1cbc009146d0e2e0048b12871300245f34383801228e21bfc00917c90da60048bda86cf002451a4365801228ea1b0c00914790d660048a9c86a3002447e4345801223e21a0c00917610cee0048a24866f002447d433380122ab2194c00913a90c1e0048ab48603002450c42ef8012296a175c00916010ba60048b18852f00245794289801227aa142c009076d0a0e0048bb884cf320c637828718fd09963f782670195047e668811f1b8908d600482351b7908fe34f92b1103108d60048be9156a28f40bd8810845f05149f7422d8636120c00e422b8eea088e26381711dc50846593820b889a00d2104c009154600145d942038d5e1622100d199033e1d142148ead09a9070e0e184af187907b600483671c250776204852c83131184881803483030c4c0c04125801200d45648633081610ba082c519006a175c289939125de20741748f3318c2054495b90851dca1bd2017c00903aa077400481d5005e27548e48aaf1a5a00d2017c00903aa00bc51d81d30012075401a90a3020900be0c48035005e01c43518cb1141d00be004802f0a32062435181d5006a074c08284230012154451a81250a26175c0a8940320a900be28c81d5031200bc211800903a6041428c8551033200d428985d7097a07b451b90310f661ce47b48c4f0cd6501a0f6c8e1192500be00481d503a6041401a85d700de06243518199006a12f428c84c71c7222fc0178afb0d222b120f0c5d715d5077e1c98e0e83ab00d4289818903aa51f434c41d58bae00d20c4c1d5000a062401a81d312d6002400289df21c21cc475c91c916922b220eac00903aa07760e9810483ab06240eb80090fe604340ea81db80122aca0ebc009176d0626004803503a6062466681d7214628920ebc0090312001401a81d3199a428c4e9418983a600d43f981d7000a076c0d693911036201c8e4827512ce0bcc309818883b7074c0eb80350a260ecc75d87f304ea3a64178855907860e043cd87e50d32282c36641d7806a002408287f303aa002428987f313aa01f48e482750bae184c17a87b5155d0756104827483a3002455690dd146906ee0cd82af0b5618720b5c97f287102763088002806b00d4002809d157606ec51f80f0813b002452e809d006a001455e91c902d62aea0ddc035000a34c404e8035000a2af461785e282ab0bf43208ea910dd054e34e8313289502760048035000a02744b281d314ba4b944eb409d821a002401a8cb305fa00144eb8b89006b027401a800917a62e540048aab02ae28ca04ec00902a606ec5878bd3155605545d7827514661fcc5ea8a09013905560048bd31556) (ReplayFast.packedGroup 6 0xe4108802500b202ca01cc05700560024012821100b20c4412e82471f4e11ac01c4059805604ec0124057801231bc0158025042235b402b8cf5025e0c4412e8d6280af045c016c13b017500ae004802b024203b4016808300ae35ac67a8059042236342cf88b10ac211bc21480a1021e124c1dc87190f2a12fa02cc55d01d9015e02c8057019500e67098e111c3200e46c8405782c2015c041802d005602ec0878d0280af015c041802d0056002401280e901760c440a0810f018609741218cf90fda342a074c0e900b303b402b85ff010600b40158009024224d4012822503de0ae415f831d081e365c6cf87ff014211ac02c8d9880af00b407681210056009408e8233044a2eac7938056823b00b40158083024224fc14680091b6a167449a81731b19020e09080ed004a0af4016802b001208446c6859f023a015605d830911421792016c02502ca32b4160802502ca32b40048cd7024232d42ce802b126a32f402a82250106336c21582c919be49b45d6875b0ebe1d443d28705005a07da041c02b024232d465e822500aa00940b28cad0012335c49a84ef19be16e410b875f0e0a020c0db831081070434041842919b106de12e8cd082cb00ac0db80bb0056048465a800901da00941088309019608947938cbc81db04840128b050006064431f80ec824300240908210828302ec08782bd1a0d03a607480248243009400482530bd614cc28e8f1e81470e5415a4059885246c41dc402b801200ac1f5805918f205dc1084059824200ac63f8b2b07d6317c0518c87041e0164633877f068e322202ccc9b0cb6002464885990b560f6c0198141066a0164268846b018a05943f58729193217d437d420f80560fac5958025118e3222051c02b07d6002401280a306861f1c10840a380560fac59588db18ce048463f80091922317c02c846f192501660048c911936043405180251df61e8c38881350422324c632825300b203d42498af51931048601583eb004a0c441278c8880570094071802b01670c4412e8c888057009401582bd18ca038c2ff8bff057e326415d8c8f0ffe167c00494331eda324c059849305020e741d281d309d5038e00482108057000c01282bf193218fc6494009804a00ac00180e301760024090820f16550486004802501c600ac114822f02423362117c009004a038c05d802b0006083e15f82bd041e0322114c0e3017604741148009004a038c05d822b857a0322114c0e301760474015800916ed0486188819104a602ec09082c91375083e090863f1931048608b811d1959032664981b71a110026004802501c6011c0158eb301762c7458181170e662512004c02501c60024480802b019103ce367846c81e3000c4dd82bf1606192458d40e3804a04ec07140ed857e03b2071c02501c600ac00182d901da18fc58240ed99be0a646b940e386121c7a015c0f101c600ac07685a9004a4efc458861f07de0fec090830901e5048601283eb1932083c129836c81e700d438f85e91b1a10b457f40f180564efc1f78035017603c425e81791c8103c69df802b07de00bc0ec40e3805603b42d48025057a4ab41f7803501c603c405d40e3805616a401292ad07de009415c83090e3e03ca015c0ed0b52009401580351dc60ffc23e80e3057a0ae407880bb061203ce06585eb063903c625e8c93036e12f468440e98612032a071c0351b1a0fac2168379191a2bfa02bcd85051a32f2015c0ed0b5200949df812100ae08ac01580cb01e20ae42098774805705842d4812108fa35240768025062203c43ba81e70bfe00aa02bc0ed0b52038c02b80e9038e0762074c0bb060603cc6c6405781da00942d493bf01c604d4752810d08fa11ac20e8379060622c46c6893f0ac2124c321843f15fe4d7411082470f6e015c074867100e1038e2d493bf13f204841f98025041e094c07184d7060608a401282c50dca05e2114c4d7004a08ec0b082e7039207620dbc117021e33620b0c3090049048629d854281e308ac36c8774805713f426583e308a100960b08025005603b624193be81b3113c01a402b805600940b081210422167c9df83030c3e0d7c06c80d30d5a03b42fd80e5006a148c117851d03a6112c788852f0f6e0d54198849101e20f4424282971fba22d2090c16104220bb401285ab005604b454488b105c103b607682671aa606dc21482871ad500ae0b08211113e00942cf80bb158a029c24e80ed183e00d49c5888b038e042a012c0250176000c0b08ac5014e08a4433873311de23ac023802b0242374c6ed88c5059a1e8c50e8c191b1108a60b0802501762b140018dd50cba0a2c6db82d51c7a18f4709887f1c71009600180250a2207a42de8ecf000607a414a8025861a0094270800302c208a40f485e10a22034c18d8fbd048221fc1b186650c0a230426a901484830c6c00d83a906160b3c2789015048234ac131402582c2000c114830d03d2178428885bd01a6036418d83530c0a0b4c4608fbd202a0f4c193802508a60d8c24d914a86a7058400d887f0cc90c360fc8002852b00d400180ed052a19346494295800600d40768295061a143432e430d80060c3428841b79b6a10a46db416182c2066c0018529027e0b542884161836e249429493bf08c615740db82af0e3e0fbc12b87d5009a04fc2d5801d0fae058434081c701f2)))) (q (q (q (ReplayFast.packedGroup 6 0x91e20e8400848710742f5403588a200d2120c449006908ee225803484670fdc01a422f87de00d2114c3f30069023e0478034842f10f401a4215887600d2049c093006902460488034841f177c01a420387ea00d20ffc3f1006907de2f0803483df111c01a41e9888a00d20edc44300690226044803483b3146c01a41d7882e00d20eac4150069074e1a080051541071619d800513a5070667182ea837f0e5c00289da836f1f341b041939ab20a0a0c7c345000a2292010c021066d061e1a88005115105d613a838c82af001414b802f02ae0a220b9c00508d23f0c19d417183a602ea074c00501d105b69ed802e82d71e5c05d416583d2000a0b0c831027f04fc05d412d860a0762070c0a7025a03820acc68d0a11054e3ac84fd02e2361c252803502a60bc424b8c3e82a714f429d8c23184e109c4734149820a0aba0a0c04d08a609a2067c44d019e00d209dc4270856324a092c1c5024904be08282b6824b071c0e481a282431404467411f81561a9c004411984be002208bd2450011038e25b84bb01c600141e241058eb20022066c2510011027e3148858805f027c002802f02f2033405d89f9006a428c1b240e98bae117a066c02f02f2027c23f80e9087e074c07f842f03fe0332017c09f000a045c01a802f085e04641b4836502f6041476b837e820b027c0028117005e10bc08f83650ab200d408c83690972065c0ac810528f60f643a3812120fd047e5b6809f000a045c01a811906d200bc2178365000a52741bf4119823e0f9408b802f085e027c002811901760d940bd835d0b2e01c4092851914d2080c0eb411f822e00bc217809f000a0d940bd80352722207479990dd23be4e040384117823e027c002811706c9047e08c80bb03a604bc04f842f000a0d9408f815918ae01c428e80ef14d2075c2f186af277e048c4468174825f027c08c80bb085e00141b2811f02b2315c03881970a3a024c534947b03ae1d1c357909320fe03ac0908309111a04fa08fc09f000a10bc1b2811f025e469c1bf412f813e00141b2842f025e075c28e8a68825f027c0028369018a178c0ac411f885e027c002815906d2031408f4121813e001408fc39f0bc6075a08cc119023b04340ec4119805e043404f800502b20d940c3811782fe147404f800520120dfc26190dd0b2e1cac37f83e5103e41442e88835089210fc2048bf681db00d40bc89f881d311fc315809f03a6457421740e58aa61f2c27940d39d3600d204fc9df03b6034c5538393013e00240378ae51f721e6c964409f81a603944ef851703b62a9c1c9817f01d210bc04f9115292a443c3a3848502a219ac3c38b2f08c903a60e983b5239202ec21f82fd268212dc06580171bc1039655389df02fe076c23f86a91ff6287c21781d305fa02ea069c9df02fe076c069842f075e039413a874b0f1e1fcc34e831308fe1b843c3853681cb034c21789df03b606940e980bb05e2039423f8a1f02a6063a072c1d301760bc41d781a50d660d7435781d50eaa0e043f991c9077e09fc11b843f253e4d0425b8dc90196123c695858a81a70dac4ef81db0732034c179816a81a7076c4ef80d307624b9423f40d38f1e0c4c0ed839913be05fc972835b08fe1e242f18f33090a277c0bd89391e722b3403780090649030e0378bc8812f09e4021408380b600fc04b81710a3a27e40698083018602bc0e3925481a7072c0ec40c380b600fc04b8171012a094477980bb018616ac44582ad023e384a061c05b1de600fc04a825104b238a2041d06b0da6507a02ccebb04f9010e04182af026e006c02c85830afe15dc01c85850ade010c79d92a88087030c04183a905c200e42c1857f003615dc2c2810d008638ac12580531c25010e02c80c3010615641d482e30daa006c2fe8e7507620e4417082150a1615dc2c1857f00720abc0688585008615bc05c860d00ae03bc24d9345092a1334777819518220524232844d0cd64c3c1f280d301ca03a426984e9209d03a623b84af087e08243d5845909ee276a072c7bb0f7e3b4c3f281be81a70ad421784eb0a9a12bc23a87bb29021efa059c3b104f900e615780b307520b846a989492466093401c405981060ea42c182af00b2034c9a284951aa62524919812d05c225a462c40d381a60ea40bc85ba81a715dc785801a80b3006c2c180130016133402c84531dd9030e15780b3825a020a02cc2af01060ea40e982852831010e00d8043099a05147764043855e010c04183a90b0615dc2b7801b03820dcc06183b10a16016406d848301a60dc40d580e480b3160c1d4801b055e010c04181c105c202cc24a927d0432016406540c3855e010c0bc8b6d02d902ce9df801a81070abc00d85fb0166030c20380e901c248a404140c38a321cb2041c01b055e0ea405981d9010615fc0bc89090bf6046419680c281d3006c15783a901660764041857f02f224242fd8119065a010c02380c3a8d64adc06184c0810715bc28583b5005e020c8fa8b072315038e25d84b7157d030e15780b3121215fc00d930f098902ce00d82af0bf60ea430c837b032600e2041d1f310ca186202cc5771e16288a02bc26b04de032a012c2b700360094475802b815604dc0c9402580de0026012802b0012015c480821080af009401580e30276009401c82bf0fee2c7405d82c9128a045c58140398012) (ReplayFast.packedGroup 6 0x6941d7800f1d7608f4081869d0a7e004413f85050a0e1e1432a82b285b34e340a880211f3e477439d4295851e01c428c802f03aa144c2eb82950042313c3438e5e852b1464576802f0aa2003c34e9054851f00bc0ea85d7099e19c414782d900420a5430987b700050b6601786710a2615446544295875e3aec0d28b850e9609d43c786b107920c7c987858110990a3e0ea8237897a38fa0eac02f046e0a2c038867103a90a2e117922e846f00bc33582370516008472f8151052201c2145c23700e214941178179256e32dc3aa42378cd60756292802f000a05e414581d5046e45540104237834a22243f986af05ea08dc6ea428ba4f217dc444802080db139c74681a3011601b2122d3f10b62009400d82b7046709dc932420984ea00820eac4b7097a0e5c084807c838b1e2c010413982720f1c15b413982720abc2ff88550272009c4509274827316ac44e411f80fa1184083810c81e719c496a40ad83aa00d2054c1c502f200240168527038a156408f80bb02721a9c12f824510ca02b405480f30a8a13f414784830482074e25e8c3e838b00b40e0c79d0a49067602384e48327188c791810a831f13ec2828240830f09f406541858036120c157417383ae208c01a414d81560a1a07cc59f0bcd03de0aa823a81b3118407c907481a70f8425140b5801200d4107858480fb1184069402181b213d405a807d032600840e28b7515ca17443958fb901ee3df43cd8171029a0e440b98209218600ba0b9c1550212090401a8041030905367be81c502fe145c7b086c9247e18a41eb8409091503de03e81c515ca1cac05a81930382107c97140d980fa42840e2407d80fa036405a819301ee23dc0e2814d06b22bbc0c7819c829b02d40c9807d038a4b9406cc171038101f607b88f700de02d40c98555038a01f427a80d9201a0d6206cc4c3038a05fc86e85970e561bfc1f287df103e102482885d101b103de05a80c382f22db205ac233016a18d431c8209018603dc1178b8103c103de0618021046602d40a681710382146495b8f9d0cd6126407b8b230cfa0e1a07bc02f02e6384c05e8358818702d4119802f0c7208243178629029a074c37e861103620a04061861d0005030e28c83390406082c95b8f9d026e024c29040b5846602d428c814d005e030c07b81d30c2206c41408187095e082407f8296830f06c473493f10c3a025c18c8e2481ef030c11980b50a3208bc95b8f9d09323862061c0b5038a030c0178233016a14640a680ff094e425c0e985410c2212e448f8e68818714ac10440b5838a05340b881c102f608cc07b80b5005e061c14080db01860a5409f82090516191c1dd428b81d60a2c117840b23ba4252145c519256e3e7424c8e12818707140a68171038205ec28b806f02623ce4253873104123ae406182f90c8e191406590310125030e0e2814d02e2030c0e0418780120bcc06140b583a602d430a81b0816b03dc0a68171038200bc16c81d3046614640178611029a0a04010828b016a127c6e6833905d622542018305078219f47d4833d271903de0a6817109420d640e281c102f608cc28c8517004200bc2a88173030e03dc0e9861103620a04145849f06720bac1e9830507820f3433e86e5271a0e4452743058502127c10780ef1b990bae04b81fb26b90a2e01781d30c2206c49f893370c3a025c18c81fb019606342ec8dcb0c8e38820d8d3bf000503de28c84c70a2e08bc59192b71f3a054407b867d036200240378f3483630a0406d8883027e0f0495c828a830f07141ac814d02e207040178173094208cc28c8021086a032c13c818703a62c8c17581b10c1a184c0fd80db056d0bae2a88f4d28f607120d8c5d70a2e05449c6866b21ea15443a3882b23324f1c35b839101b6220c34e81fc830f071421a80cb04f2175c1ac802f0aa2145c0c3818f08d6184425c847303f61bd405c8137192601cca3d92ef0e761efc17f81b108f21dcc22d8430846705340b888f7038200bc33882eb06b208cc178c0bd1c7d08ce0e288f7038200bc2ab82330ab219c42618e7f20ca22bc409806f20ee0f943ef82ed881208ea119c8f7005e19c42a4855b09f213d42eb816d03a608cc96a86dd07ca1aac98791b685d73f740e242338c5218e410481c50a5613d20a6c1c505d600bc0a68ff711ed0536175811d038a146411990a307ca472410481c5045e074c0a6936a8467071428c92b722e63e72027d1bf02d220a48f68233009d0bae1ac82fd005e071485184f5038a145c9d083c30ce21e6ca3d88f68133017c04c42d9947e11a214cc07f097a324a07cc5f906f103de07b80f907bd0a5e0aa84a880db139c01181d700d90a5607f813e8523076411784e2851b00d4967823a851707540ac410d821a2fd204cc10d01310a1e0868b68812b043404a410b821a042a141c10d1d8902ee0868310811f023c05d4093812602ea044c0890175036e06d80ba85030c1405d4135826a02ea09ec13d0175023604680ba81ff03fc05d40fd81fa02ea13ec30f0175021e04380ba84f30c2405d40f981f202ea07dc0fb0175034606880ba81af035c05d4137826e02ea07bc0f7017504c609880ba826704cc05d426b8a9a4342078c0f102c9020e098808284d30a440cd42678a1e0e3a0a3c32f028d098e19e8f148273094409c4099883a0262126c41d0809)) (q (ReplayFast.packedGroup 6 0xa2444b81b68053001c009809f095e023c0388029001e001405182e90c56130c28784f502fe165c07283e505d9028e038815b0026027c2578457011e021c140850f0032058c007819702f63e3406581fb014609d43a487c901721f143a0937a8147107c8d2409f811e01c400c800f000a0eb426990910795023e03884c30a1e00640b180870026003c00285e30042128401786a30ce23e1c2388366805304f409b802903360064043800f000a01c413a84a1005e3e1c27f800280531834037801902c6004c2a9800f005e01c426186710052115c04780210d460e8c891408f805e01bc043800f000a178c5de8234810f001c27a8019001e0024017813d026e024c05b81230369001e00c8013001e0014003800907fa01bc09b8087075a134c014819702f6145428c88291e6a054495b821f0805021e06284ad19b1001e00382210486176c5758012810303bc7104079804209d400d4007819607ec13e8019000e04dc043808d003a0adc157827700f209f40fd82af04da0adc3068749013d01e628c93f107be100c95b4007819607ec13e80190102023c28c93f1000e034406b807908062254392400784fa07ec00c801d055e09dc03c80070a3e12aa047c60d03f609f404782af0e9209b404fc02f000a003c25080210032058c35186bd104a20bc3c6873f1e661f6c1bb8f9f0626054423280710cd64e940e8408f8c1a004c2058019001e02e404780210bc6001403885130bae12d41f383ad2122134a047c60d000a01c428984c30bae12d45f083ac8103032c0fd827d0032003c002878b056e006c18d8021094202e406880d704da01e401787ab0d4642ec39b878d06ea0e7c1ee407980f2100c95b889522960f7a03cc5190cfe0ce499a84aa80e70ec4010401980320a0400980730966006406d832f000a375466c81e1048608840fd82ff219e35b2039c0ed0032036c009800f0bc600bc2a88553000a008425086a300e61234244822f08aa01c426187e7141d01ce01785510c1a154c01086a30d7a20bc39f8f9f02a20a44017860d0aa21a8c35e882500e2099c26183e50baa0e8a00cc013001200bc09e81370c26000c00c84b3012604e40654019a4122a244ac4013800a004c1cb8019070601cc0db84c301fe003c144850f0cf6027c8ae4073800a03fc84b863908c20a5c0b6836680330014009839701fe146406190970a821184017891f013a0d9a009c01901860064007800500260e2c1d090910739004e00c800f000a03fc039801300120a0409f80b901b6035c03c8081192612e41d68c570161004e11080ff027a04dc00984f5011e01f414b81550c6e028c12090f1281a0ada051cf0b16620ada009c13d026e0074037822101fe003c2ed80a50022036404d8013020e24dc29f85410c0618a431b80f50146037c30682b7040e179c71c40f5803a1b040ba83210781037e0028021014603d4328817b1002202c78e8f3301f1036600885db0a2a01bc0078005040a037c15782750042028c07a817b01b212a420484370f621ee478e86ff01f3062c1c440d9844218dc16780f910f5029688b846120f6026a039c0ff0032032c039806f011a04dc04980a5094e118483a80d9090e186c12640a5801e00443a480f5083e029207ac005125a0eb40ad8f5e814b067c03840a3800a12e41d680b101460802039c0cb04f203fc00c800f000a04fc00480db01ae01e403980f5192501e627a8155051901ce065827901fe04fc00480db0032003c002807300f2029407ac4b9075a02c41e583a504010296065800903f609e407f800f065e001408082ff1ab633fc465874f0e2203d40528dad04ea107c1428de082031dcc3b787530e2207c467b80f5014a355413a841f050a35e2060c4f501ed006601780c1032e00647c380708033006406040e98bc6008200cc51902f6065c0178a6928f600843a383b10bc606f400480110c2603ac001813d1646006445882e2818300bc0078005071603fc84b863908c23afc14b83ad00224f6c2f180710846008205bc00900de00a403880c50c2e19c400181af19c1013e0e18020805300141d684d3182602c2007c00f02e100460fc81b0801f003c00881f9277e149c0d44011805e003c060816907aa03a4058869f00222c940104011805213d400780e9018202c402784d302d20f5400283ab034a0ebc3a582750022040c29f831f0196263c080823d05f601ec07183c5016e42dc05c883d107503060b480e9005213d400784bb018200bc308832b004206940cc804f123e07543a586b100224cfc71141d5898e00bc060854f256e4e341f281790cd611dc67887c124ca20b4a1d8e78833318442a7800507121d2c34f853f0f86263c1d0416981d200a427a800f00e2013c0b4802f018212ec3088199065600820ccc4c7034a0ecc449891f24ca339a0b4c0e900e200a427a800f09a622240108423005d03a600780e909a63fdc01740e98a6200ba014c0e9005219ac00785191f4a48bc0b485190806091400b81d4805309fc010800f0332003c0b180050bae00a40384199833200bc1fe86a3051e1afc417873f1e66465487084d2851f146400283bd09fd09fe00781a501d2146448f878b03ab032c0b3c2830531040e0d2891f0f1503a600780e880230ebc3c7400f83aa00bc1478071098e146457682950cd64e340a8816705b2) (ReplayFast.packedGroup 6 0xabc170804701c1056615282d102c105160918053028a06e40298145055e09d413b801d056e048c04b803104c205440ac924b050a131c1e988230eea0f7c0c1415984c2054402084c71f4a0a141e988230046055c08ac34f0229055e0a591890fc105160918053012e04f40c2848304ea127c130814502a3136c26e8102828b08bc1168041098e0a1406d83d3021b208c086413d8082048c20191f3012608cc17040d180a6050409e80d0815b170c056413d80a60b2c04b8053024604f20a0c04700820abc166816081a3034402980cb02820514152849f0496383a0a2c18501c20b8a0a0c053055e0b340b082491c1d04f600d8139830a187209ad26502e103460f2812300a6025c1c881350196086c09480d107921d2a09ac1350436032a09ac39103ca048c0298097078204a40658219083e09d41c283c906460674157412987a6237a091c5a90b46127a08ad36901e9044e00d8407055d040e4cd835701e904062018047037102f6167826480a7014c08180bd020200bc07a8673022608dc1174113805e03d433982f11c7e12ec05240bd820604042d8804d00a61ff433592ff022608bc017931b0006184405280bd05fa384c1278dd4822744442018b81020f12f42eb8e388207014c3428053005e03d424d86731c350406029849b020100c601882130c9e191c72241018202014c3fe827d1b8a384c3278e148203014c3fe827d005e03d433985d10d2620547b48dc50d721934709409f855a0592024c5090a8a0df436d804881132b1406d405d85ee3712029c05d21e207ec0f58053019604740818a47005e05e417d85d901121d5426982710041014e2d8804d03f6017487884030202027c06581d902e2041c70985b1009a017420181fb0bb20be470a8dc503d22bd414d813500a5041e01080a314d201c204fc1d90206156c04f817880bb0174080c1fb01dd017602e802103f60f94080822f020e05c406585d9005e044c760817d1259022603d82fb0bb2145c0444107820208bc02e802103f60134065802f05f61a8c2ec8107101e2602089c02f116a03a4210410780f637147098c89054e3ba466881131a0504060fd824303f6032c2ed8e14818703bc70a408984721d8c34c4067886613b421c406385aa2e8a02ec05d02021d2c08e405d80c6036c140805d027d018e06d8101009a16c411181e3022a069c22990fb00c6019c30c80130ab61424030c3d302f1017609882230202030c0fd80db020e1dd44f3804d0b62078c02e809b00c246ac13d849f0046347c36b852480c323a4a1b82b080bb088c02685b103c6022402e8061049a3a1c208801302b1041e06d804d0b62078c22990fb011201740308619049a0f4c75a40c38186041a08ac0db044604043ba816a820f036c080804d0b62088c0f1824d011205040b541018d5e0404076410386862ca2080c6af0b620134061824c80bf017c04a40498cc6181a002c0050091031e00280c681f3001422c40f5800a1212074c00508f50396002845c81bf001443940d9800a25ca068c00507d903160028f0c817f00141e74001800a000205bc005074d02ce0028ac6814b001419940a3800a0ca2043c005060d01c600282ee809f4efc582404583c60d7c0c840318426257471c4029857a0b2408a801680330b540b0401389ea1464126401182ba00ba006c5db097a399a003d18918ed00160068007000a05bc3428071005e44747fb8300801b00440038029010e00349c683170cc2027a006c013001a0fe428c93f120b615b40228087009e00a42638011000e1c6c425832507661b54051400d810e001c01481830a320064043802900260044003800d266644447978eeb07a61d5405284610062121a052c0070e36011428c84c71096028e26c8508813f0ec43c740458026001c01480870a3208bc14593332222027c7758755014606340098011000e003408e80db012609f4243813f0a8229fc16880448147021c014800700260a2c04f800d26660f4c8888291045e131c0c190230a3200441058173007a02ca04fc013052208bc04380070052060c28c801127e20ce4246820b01b61bc41d9811c810f004c0178021010e0a2c6a08290810f00bc01086a30aa2004c2eb8513010e34549da4087800e1464263808718ee46242bc91110f220c5a043c5d7000e126c70a404f800e00a40c185190a4a175c72483391e9631da014c00702bd004e009802f0c2200a2009c029000e00141db815f005e19cc1fe80130022013c0108fdb10561f949ce80cb002e021c0028007076e19cc18a870f0c96370a043c00704e5013e003801300220ec419240298026146400380032662247c9c6814523ad004e0038005005e265c1db8611000a001c48e882106010046008802f0aa2001c30980030fae004c0b88157032e00a4417873f03660544212831700e100a6003802f0c26000c3eb91d902be060c2a88005285a4f1c01083d10a3200661d88e8a802700bc309800900de02fc00982f5017e001c017861300061f5c8ec800505160f446ee80a919c1004e17a84bd0bae04a43908658801f055403e82c90d11001e003800f0239001e04380050032004c269800f075a001c01484f5009d023e2888002809f4e0c53480e907a9004e0478087001e00142f184a1005e021c00985e3009d023e06180298026003c002808f0052))) (q (q (ReplayFast.packedGroup 6 0x3c06582fb257e062402e80051b91005612181e9001e02ec0228089007a0a7406e82ab012a46dc00a8f9d006d005604485a1257e16d4a2b8014807b003c05d80450112004c246859f0c32005404a803d020650a420c408d802a0252044c00f050607ba035ca11001d019e5bd800e808b003c48082530176012a012ce13004a01140078055897a03b2022c00f00ce047201cccf3073900961048e130072151c02280090eb20092022c0a90072151c00784bd091a08bc08b40398072052400784bd007202243eb859f008a02ec12f825300aa01ac27c8503016902260c8819b04a602ea01cc0390152041400d4039801e00e408c80ba8073215400487590071020608e800e80ff13d4120403582ce003a010c035004101ee1b58bfa80eb3a1c010405980b20082035ca49004101a6a27802080cf1fcc010406588a6008202fc36b0355016e3578020802b0054030882280ab05e4909404b80a60602024cddf1c92193c720400f8092036c02a800f0062012c108813f00a613ba025c00f00aa016c049804a80b701bc01885d703c239240bc863916ea06fa024c055001e00240b280311162135c2d4805f0bae016c024863902f1017e04980cb026e1764918405b8736078417980b680ab003c13c804b819617640614049801e392201ac3af034a240c30540138a72121a007c013001e00d415182810b3e05dc024825916621d7446b81f305c10126009803500a6003c017860d0ba201040fd80f50ce64ee2020cb310486170427a823a806b004c14080db003a003c30c859f055e09dc13a803509920104030804b0b6a01248388b8518ee024a024c04b0a3220a467581710046015402484e280ab33ac28c84df2496050c7b68feb08363ad2025c103028e00f407a803719d612aa020cb6d0a4a090c63b808d04c22e1401bc7e9020500d600980db05020abc007801d0c32167c09f815909de001c7b681fd01c1004e007859f00aa003c082859f0c3e0c0c01c400f801e00d4007801304f204ba007c0db0502003c2464013802600d609b8008802712344f38008801f014c15b400b80f63222003c037000e0a0400b8013008208bc007804b096e02cc01783e5001617442a480f28017001c00b80350016004c0298ee9063a032a025c007002e00d40098ee9006e014c0038013057a005c065805b03221864140800b058a010429281ff09ea2b7c10a857d02f201840258b3a80b700dc0038281002e002c00982c50082149400781ff00a60aac05388f3010a08542be935d02f20184372853b01f9010607583e5019612f4093871d00fe176c8238066806f001c00982bd006a014c01b8403048e16a42d681910ace4e3201bc00700260af40058035002e0a0402980370196038c0208adf00b60252020c4f50b464b3c26385e50b7e110479181cb0216029c057891f032100de00380130502042408e4013800e005c06580070026005c029803701de359201bc0130016001c00b8037048607a4649822501de364a01bc5d90026001c00b80808027002c0038017050212f414b801305ce047425b83af076a032c0028021006e0e72009c007050212f414b803503ce09dc14f82bb053a004c746823d21f6038a009c12d000d002e0038281002612f401a80170082170c2e6805f001501060038281002612f400b927500d64fd40054013800e00d400b828100820aac009809903d226ea009c00700820aac00b89bb0b46170c2f3800700820aac4dd8035002e179400980ac8083001c01a80170502017c16080c9050100d600380170502014c0238041006a0b0415c819100d2324c03280ca80d312f4114829701c5019679385d91a26043c672404b8396047201ac041000e005c14080cb006a0a64114403580a6001c1408017006a0104023804b1c5608ac0c8404b897a038c10a829709460af49668190806b001c00b828100a6032c0208adf097a08a40d680e2801713d401a400780a6001c005804b008205043f7404b8016001c1108053009603bc137404b800e002c0258065043a0884034809b03b501a6005849f0246001c110804b0af2014c04b806500d2172c2e685090272014c39a8143029601d408a406980a61334263873502250196110805300c9012e00580070442014c025806581de21b2025c00b093e001c110804b0a06019493a887d02c1012e02980070246025c0f283c10996088400980688017001c1108123048649ec003805303d22872003c12300a6025c068800705be1e041728277019600c42e880e107a604a40fe85790b82083c29d853f0306034c017810101fa0adc30681350016012c1fd80890f9d04d612680131e4612ac33593b881fb011c06d8013032503860bc852d1bbd022602980470a3e08a45c28c768093131c26f8b812222055c1a740078112034402980cb000e0514024818501b60b445624049800e0514023804905c203f40539264809309dc09a40078246014c0248007027a06e2003c4c70082048c0298185045a08bc13b84e7006209840a88006809301040918053012e044c922824d1dea079c13b849f069a076c10b808b08fa139c01181a100910226068812301c2032c0448041049a0474049408980a6044c1688265028a0224993414580a60adc0ac82ae81c3034402980cb028a03840c282d101120582070c053028a03840ac808e81c3) (ReplayFast.packedGroup 6 0x126c019800b01de095c03580d7003602ac130805f0cd617440178693102a3da41a5833f0b4219ac27a804d0cfa01540368f850a0a075c0118065029d0136278808e806719ac005802f04ba00fc019802582ba0a02005c04d01de002c01d801104fa0592005c04d01de0d2403b827d0016169c006c0970049002e1a480ef009a00bc006807704fa127c00d834b0cd6013c00585d7112a1a4c02a88151ed23e140e2404f812602f2006c04d01de01f41a4806b04fa016472d8269001a013a03ec04d01de00ec342801104fa01ac0298499256d0146017809d0031013603d802f001218442a6866b17fa028a023c09d001100ce06582fb005e032c00485d90d26184425d902e80570164140402180f60a02004c07b0031000602c802b0b220084118800900660a940008cd88067028406340098066016414f85d1001200c2019c00102623422015c5ff00fa00843228059054a2a240008d7f197235ec1678d4d006600ac67b4033826200843228a89000200246bf402b80660dbc062402180b20a7c6ea80018c9e00040288059053e17fc03e8dd28013016414f8008801b190c3248e4b057e00043278649096237a416a8021056e16c4026871f02c2003400280928043011c05580208003193c32485d107ca109c10580810002020c25882d51a0203640158cca810700342e883e5084e082ca3a80810c86192409982bf1a32036467740018102109c2c786430c920004041829d053633bc65d82c3197e089c0fa84bb030d020e00680810c92193c2c784270002332c1508d5f096217441f2820b0126032c167829281030164152864f053e163c2138cc500030034237803307d23b74000407f82aa01fa03ec5a9004901ee17e800d1baa01ec2ec80cb00ee005a03dc00d05fa01ec0658dd51c26097471c407b844207b203bc00f005d00160028402809f0014027406d800a0a32035c0050a3d019e002823e80c700140dc4061800a06ea02fc0050419017600280f880b300149df4055800a2fca025c005123d012600286f4808b0014834403f800a38aa01ec005266d00ee0029330806f00149954035800a4c8a014c005248d0096002861c80430014073401f800a02c200ec00509a5006600280a4802b00141ea4013800a0ad2007c005277e0572006c00501c604748e48054801700140238247080616b49c64009854a0062002c0810012004c0298007002a005c06582c3000a0c74009800d0012005400b80cb006a08a42ac80530016001c15f81910c32186c27782c702420234007401580160024009800700a613bc5d1800e802700240058f6d000a121c2a080130096005c0658035006e063c00a8503076a1b9427781ce802b05e400640138026002c0078ba30016001427780308027002c2438541000a004c1da80150416063c04181ce802b0014083800e80270024005848d0c32003430d801d00c21564009800f002a290c01f810c802b002c24384610a82004c002803710d200c2006c009001600340258024801b0024002800f002a00342dd401580160024002800f09de0054006c0170196003429240158016003c49d80671bbd002e002800b002a120c0b24015801200ec156860d002a18a4005802f000a003c235801f097a26fc2eb943505f639746be880521e601da00fc029002a0114367803b0042002401e8f170c3618d4369800b01aa037400284f502e60164024801f1206071c02f40498012037401d8015008a001427a803d00521b4c0b986cf1e2e0494040404582f200a201ec005001e13f40e9807e8077002c00281648043005416b82db05a6002c00480d501ba0014007803b003609940c2803d010200840e48045023e497a022c015000a003c2e3807f097a01ec61f8f16807b0ed4040403b80160024002809e8053002c012c00500910056002803100170024155800513760204163800900160a9c0028121002e0b0c065831d00120374002800f012a0a0c29284f502e61b4c0bc400b8582002415582a7000a005c16480cb02560212004c00b0152003c00580bb0012094412d865f002a003c00580bb001209440028029004a0d7c045809105760c0c2d4818f03460472012c00b001e02ec0048251000a03c200ac00b001e02ec066800f097a001471c800b001e02ec00a813b04b60f94002840c802b003c25e801500160afc0028e330a9626ea00acd8d1606120c719400b800a0594005800f05ea001424180cf00760534005800f05ea001424180cf007622840128d4507361ab46a99233129200dc0aa925f0d9e005201bc00500fd0096005800f05ea001424180cf007612041af88bd02a617ec00ace79050d002e0028165001e002c26b8063055d002e0188005800a03bc007811d000a098412e800f001612f46ea82fd00d6028a005c00504c20024125825704ba083c0fb84f50a4a05e404b83b500160b7416f818500360abc0e386cf047613f478b400b876a079c13b812905aa058406e806c800b003c0e08015001e001406580250016028a012c005002a0094709800f097a12dc065800b001e04740df807d039a077a002c0150012005c0078179023a472401b80051c2500de01e800e802b005412f806f0ba2003c01b803d85fa371201bcb750145005600780150f3a00540f7855a802b003c06582fb002a0a0c01b828b001e01740748dce806f)) (q (ReplayFast.packedGroup 5 0x4031859f00ad0026002800b097600040078137005a002401b82a50086011402b40038006001a004c09d0009001e0038087001247240064009801a00140048071000210242ab81550972175c0518c370f5d0026004800d80ba002e0008e1280130014038802f0a9a18440008007010e02fc00584c70a3204740518a6928f6016c3a3882b001a065429a854500961adc00484671c4619ac07a84b9245e12ac03a820301f60f84254400d800e021c9d580eb2585002e002802f0a9a22d407493db001601bc83280a2801703049e681ac800f001c0514009800a18442a686730d6d001e361800901ca001a004c0090016047408490a3052d002e004817101fe01c425481dd052d00263148007800a1b0c01781790c22019c5b680de800b00640028013000e3d0c00e4007803200140098399000e005473d8f70800f00040398e0e800b0064001c07b02e10006000800b00420032000c00b001200040028003245e4e3428c85a300a6012400d855b04c605e47d4804c8007003403d800b00121744000802f00aa000c308801f0ce24b5434983e5102a3da47c28006800700040014007800e002412b84c9008100360008050801700040084009800200bc023802f000200940b24007850201e2000c02300020164154800d001200bc33980f503f6032c2ec82f91bad000602c80010c52001c0008629001a0164005801704fa00c200bc0170196003401e802724ea288a00bc02b001700bc03d8009000a005a000c00100b216a40148006800300240178005007e00ac006800900b21834017800500160a9403185a9007e0004019803b006a12e4105809301960be4664846f1bcd00ce00c80331c7100fe03d80168077194440287e50076414400e403b90063da48cb820880170abc00680230016084403d8136806b48bc338801e806712e403f805c8047008c01485a90012001400b802e804700bc0048059000a001c00b400d80b201140068035006e025a00bd22f01bd003602285ff007e095c12e82ae8013003401180cb0012167c12b825d00c50026002803b001212ec73280230196016400b803b001a013c15780050066017c16a8d0f0222338202fc009097637c2027c0090976008c065800d000a095408d403b8046032c00680051c8e016413e800100c217e4019cddd0c8a3942011c221007e00142ec8e46801b00d4002800d1bba391c3278e3e801b00dc01a8059012e0112005c0590b520032002c66b001617440178693102a00cc077825700d602e4011800500b200ec17580448047002425d861104d50016019800b01de095c008806b0b42035c0118c77000a2e1444a91108047) (q (ReplayFast.packedGroup 1 0xc04980cb05f200046e24003800a001c004800b097612e427a84af0006003c09f80eb001a014c2d580f7047600a40df84eb0a061fec0348038801b) (ReplayFast.packedGroup 0 0x5e001404e8005001612ec0078281000a001c00584bb0972)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29647 : (runProg 6 (evenMask 217) (s29647,get4 s29647 0) p29647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6319 := (m.poolC false [17, 30] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6579 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h76 h78 h80 h87 h91 h94 h104 h110 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s29647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z923,(R Z4943 u76 76),Z923,Z923⟩,⟨Z1779,(R (R Z6066 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u113 Z2718 113),(R Z7686 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z161,(R Z4056 u76 76),Z161,Z161⟩,⟨(R u87 Z1083 87),(R Z5093 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1979,(R Z6819 u28 28),Z1979,Z1979⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u87 Z340 87),Z4520,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1228 87),Z5258,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2234 107),Z7114,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3351⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4788,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1509,(R Z5492 u126 126),Z1509,Z1509⟩,⟨(R u113 Z2516 113),Z7479,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R Z4989 u76 76) u126 126),Z989,Z989⟩,⟨Z1841,Z6462,Z1841,Z1841⟩,⟨(R Z2783 u120 120),(R (R Z7754 u28 28) u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4132 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z5140 u78 78),Z1127,Z1127⟩,⟨Z2038,(R Z6872 u104 104),Z2038,Z2038⟩,(R u45 Z3113 45)⟩,⟨⟨Z372,Z4568,Z372,Z372⟩,⟨Z1287,(R Z5290 u126 126),Z1287,Z1287⟩,⟨(R u45 Z2298 45),(R (R Z7229 u30 30) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3399⟩,⟨⟨(R u109 Z657 109),Z4849,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1585 27),(R Z5623 u126 126),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2550 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,(R Z5023 u76 76),Z1019,Z1019⟩,⟨Z1877,(R (R (R Z6579 u30 30) u94 94) u104 104),Z1877,Z1877⟩,⟨(R u56 Z2844 56),(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z262,Z4194,Z262,Z262⟩,⟨(R u87 Z1180 87),(R Z5166 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2102,(R Z6961 u28 28),Z2102,Z2102⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z4733 u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5350 u126 126),Z1341,Z1341⟩,⟨(R u109 Z2326 109),(R Z7280 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨(R Z748 u16 16),Z4882,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5730 u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,(R Z5066 u78 78),Z1035,Z1035⟩,⟨(R u109 Z1918 109),Z6724,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2928 113),(R Z7833 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4291,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1197 87),(R Z5206 u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2202 u110 110),(R (R Z7007 u30 30) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3261 u111 111)⟩,⟨⟨Z481,(R Z4757 u78 78),Z481,Z481⟩,⟨Z1450,Z5396,Z1450,Z1450⟩,⟨(R u49 Z2492 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4920 u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5772 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2670,(R Z7661 u104 104),Z2670,Z2670⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,(R Z4956 u76 76),Z929,Z929⟩,⟨Z1784,Z6174,Z1784,Z1784⟩,⟨(R u113 Z2726 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z174,(R Z4080 u76 76),Z174,Z174⟩,⟨Z1098,(R (R Z5100 u78 78) u126 126),Z1098,Z1098⟩,⟨(R (R Z1993 u104 104) u110 110),(R (R (R Z6839 u28 28) u30 30) u94 94),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u87 Z346 87),(R Z4547 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1233 87),Z5262,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R Z7139 u30 30) u94 94) u104 104),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3372⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4793,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1515 u94 94),(R Z5508 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2520 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R Z5004 u76 76),Z995,Z995⟩,⟨Z1850,Z6474,Z1850,Z1850⟩,⟨Z2787,(R Z7759 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),(R Z4147 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,(R Z5147 u78 78),Z1134,Z1134⟩,⟨(R (R Z2047 u104 104) u111 111),Z6889,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z379 u16 16),(R Z4616 u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1304 u91 91),(R Z5301 u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2303 45),(R (R Z7239 u30 30) u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3420⟩,⟨⟨(R u109 Z664 109),Z4853,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1602,(R Z5641 u126 126),Z1602,Z1602⟩,⟨(R u113 Z2554 113),Z7558,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3979 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5035 u76 76),Z1023,Z1023⟩,⟨(R Z1884 u104 104),(R (R Z6594 u30 30) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u56 Z2852 56),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z269,Z4219,Z269,Z269⟩,⟨(R u87 Z1184 87),(R (R Z5176 u78 78) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6977,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4740 u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1348,Z5367,Z1348,Z1348⟩,⟨(R u45 Z2335 45),(R Z7401 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464⟩,⟨⟨(R u80 Z753 80),(R Z4903 u126 126),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1658,(R Z5741 u126 126),Z1658,Z1658⟩,⟨(R u113 Z2614 113),(R (R Z7646 u28 28) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,(R Z5073 u78 78),Z1040,Z1040⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,⟨Z2942,(R Z7837 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z299 u78 78),Z4426,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,Z5214,Z1201,Z1201⟩,⟨(R Z2206 u110 110),(R Z7024 u104 104),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z505,(R Z4762 u78 78),Z505,Z505⟩,⟨(R (R Z1465 u76 76) u124 124),Z5442,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u49 Z2500 49),(R (R Z7453 u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z5788 u126 126),Z1754,Z1754⟩,⟨(R Z2678 u124 124),Z7669,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z4960 u76 76),Z933,Z933⟩,⟨Z1807,Z6318,Z1807,Z1807⟩,⟨(R u56 Z2748 56),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z183,(R Z4100 u76 76),Z183,Z183⟩,⟨Z1105,(R Z5118 u78 78),Z1105,Z1105⟩,⟨Z2003,(R (R Z6849 u30 30) u94 94),Z2003,Z2003⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z356,Z4554,Z356,Z356⟩,⟨(R Z1253 u120 120),Z5269,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2246 43),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3382⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4807,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1572,Z5602,Z1572,Z1572⟩,⟨(R u49 Z2526 49),(R (R (R Z7522 u28 28) u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,(R Z5011 u76 76),Z1002,Z1002⟩,⟨Z1859,(R (R (R Z6534 u28 28) u30 30) u94 94),Z1859,Z1859⟩,⟨(R u87 Z2829 87),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4156 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R Z5151 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,(R Z6900 u64 64),Z2053,Z2053⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z384 80),(R Z4644 u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1315,Z5317,Z1315,Z1315⟩,⟨(R u45 Z2309 45),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3436⟩,⟨⟨(R Z693 u16 16),Z4860,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1613 87),Z5709,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2558 113),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,⟨Z1027,(R (R Z5056 u76 76) u126 126),Z1027,Z1027⟩,⟨(R Z1888 u104 104),(R Z6658 u104 104),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7794 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z276,Z4232,Z276,Z276⟩,⟨(R u87 Z1188 87),(R (R Z5192 u78 78) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2175,(R (R (R Z6992 u28 28) u30 30) u94 94),Z2175,Z2175⟩,Z3241⟩,⟨⟨Z459,(R Z4744 u76 76),Z459,Z459⟩,⟨(R Z1355 u94 94),Z5374,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2339 45),Z7408,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3489⟩,⟨⟨(R u80 Z811 80),(R (R Z4908 u76 76) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1668 80),Z5755,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2628,(R (R Z7652 u30 30) u94 94),Z2628,Z2628⟩,Z3696⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,⟨(R Z1065 u23 23),(R Z5079 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1962,Z6786,Z1962,Z1962⟩,⟨(R u60 Z2958 60),(R Z7848 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z318,Z4448,Z318,Z318⟩,⟨Z1215,Z5236,Z1215,Z1215⟩,⟨(R u43 Z2223 43),(R Z7033 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3322⟩,⟨⟨(R Z509 u76 76),Z4769,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1484,Z5466,Z1484,Z1484⟩,⟨(R u113 Z2508 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩,⟨⟨Z904,(R Z4930 u76 76),Z904,Z904⟩,⟨Z1769,(R Z5826 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2682 49),(R Z7676 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z968 87),(R Z4981 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1828 107),Z6338,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2770,(R (R (R Z7738 u28 28) u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z190,(R Z4126 u78 78),Z190,Z190⟩,⟨Z1114,(R (R Z5125 u78 78) u126 126),Z1114,Z1114⟩,⟨Z2018,(R (R Z6853 u30 30) u94 94),Z2018,Z2018⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z363,Z4560,Z363,Z363⟩,⟨(R u27 Z1266 27),Z5276,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7167,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3390⟩,⟨⟨(R u45 Z628 45),Z4828,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u27 Z1578 27),Z5611,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2530 49),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1015 u28 28),(R Z5015 u76 76),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1863,(R (R Z6570 u30 30) u94 94),Z1863,Z1863⟩,⟨(R u87 Z2833 87),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨(R u87 Z1175 87),(R Z5159 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u56 Z2061 56),(R Z6940 u104 104),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z391,(R Z4688 u126 126),Z391,Z391⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5325 u126 126),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2322 109),Z7270,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4867,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1625,Z5716,Z1625,Z1625⟩,⟨(R u49 Z2588 49),(R (R Z7600 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,(R Z5062 u78 78),Z1031,Z1031⟩,⟨(R u45 Z1898 45),Z6694,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7807 u64 64) u104 104),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z286,Z4252,Z286,Z286⟩,⟨(R u87 Z1193 87),Z5198,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2179,(R (R (R Z7003 u30 30) u94 94) u104 104),Z2179,Z2179⟩,Z3248⟩,⟨⟨Z471,(R Z4751 u78 78),Z471,Z471⟩,⟨(R u27 Z1371 27),Z5381,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u112 (R u80 Z2480 80) 112),(R (R Z7425 u30 30) u94 94),(R u112 (R u80 Z2480 80) 112),(R u112 (R u80 Z2480 80) 112)⟩,Z3498⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4913 u76 76) u78 78),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1673 u94 94),Z5762,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7656 u30 30) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3712⟩⟩,⟨⟨⟨Z156,Z4047,Z156,Z156⟩,⟨(R u87 Z1072 87),(R Z5087 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1967,(R (R Z6797 u30 30) u94 94),Z1967,Z1967⟩,Z2965⟩,⟨⟨(R u87 Z332 87),Z4513,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u56 Z1219 56),Z5240,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u107 Z2229 107),(R (R Z7086 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3327⟩,⟨⟨(R u43 Z516 43),Z4778,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1503,(R Z5479 u126 126),Z1503,Z1503⟩,⟨(R u113 Z2512 113),(R Z7462 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3557⟩,⟨⟨Z908,(R Z4937 u76 76),Z908,Z908⟩,⟨Z1774,Z5842,Z1774,Z1774⟩,⟨(R u113 Z2708 113),Z7680,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,(R Z4946 u76 76),Z924,Z924⟩,⟨Z1780,Z6082,Z1780,Z1780⟩,⟨(R u113 Z2719 113),(R Z7687 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z164,(R Z4070 u76 76),Z164,Z164⟩,⟨Z1093,(R Z5094 u78 78),Z1093,Z1093⟩,⟨Z1988,(R (R Z6820 u30 30) u94 94),Z1988,Z1988⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u87 Z343 87),Z4530,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1229 87),Z5259,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2238 107),(R (R (R Z7128 u28 28) u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3352⟩,⟨⟨(R u107 Z551 107),Z4789,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1510,Z5493,Z1510,Z1510⟩,⟨(R u113 Z2517 113),Z7480,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R Z4990 u76 76),Z990,Z990⟩,⟨Z1844,Z6466,Z1844,Z1844⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7755 u28 28) u104 104),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4138 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R Z5141 u78 78),Z1128,Z1128⟩,⟨(R (R Z2043 u104 104) u111 111),Z6874,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z375 u16 16),(R Z4582 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1299,Z5291,Z1299,Z1299⟩,⟨(R u45 Z2299 45),Z7233,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3412⟩,⟨⟨(R u109 Z659 109),Z4850,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,Z5631,Z1588,Z1588⟩,⟨(R u113 Z2551 113),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3975 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1020,(R (R Z5027 u76 76) u126 126),Z1020,Z1020⟩,⟨Z1878,(R (R Z6582 u30 30) u94 94),Z1878,Z1878⟩,⟨(R u56 Z2846 56),(R (R Z7787 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z263,Z4202,Z263,Z263⟩,⟨(R u87 Z1181 87),(R (R Z5170 u78 78) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6962 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R Z4734 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z5351,Z1342,Z1342⟩,⟨(R u109 Z2327 109),(R Z7286 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3460⟩,⟨⟨(R Z749 u16 16),Z4883,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5731,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7634 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,(R Z5067 u78 78),Z1036,Z1036⟩,⟨(R u109 Z1924 109),Z6736,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2930 113),(R Z7834 u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨(R u87 Z1198 87),Z5207,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2203 u110 110),(R (R (R Z7008 u30 30) u64 64) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3262 u111 111)⟩,⟨⟨Z483,(R Z4758 u78 78),Z483,Z483⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5407,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u49 Z2493 49),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3515⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5773,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7662,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R Z4957 u76 76),Z930,Z930⟩,⟨(R u43 Z1789 43),(R (R Z6198 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2731,(R (R Z7703 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z177,(R Z4084 u76 76),Z177,Z177⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨(R Z1994 u110 110),(R Z6843 u28 28),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u107 Z3037 107)⟩,⟨⟨Z348,(R Z4548 u126 126),Z348,Z348⟩,⟨(R u87 Z1235 87),(R Z5266 u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2242,(R (R Z7140 u30 30) u94 94),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R Z587 u16 16),(R Z4797 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),Z5598,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7506 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z5005 u76 76),Z996,Z996⟩,⟨Z1853,Z6478,Z1853,Z1853⟩,⟨(R u56 Z2795 56),(R Z7763 u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4148 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,(R Z5148 u78 78),Z1137,Z1137⟩,⟨(R Z2048 u111 111),(R Z6891 u28 28),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u109 Z3143 109)⟩,⟨⟨Z380,Z4625,Z380,Z380⟩,⟨Z1305,Z5302,Z1305,Z1305⟩,⟨(R u45 Z2306 45),Z7246,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3432⟩,⟨⟨(R Z665 u78 78),(R Z4857 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1606 87),Z5642,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2555 113),(R (R Z7569 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3980 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,(R (R Z5040 u76 76) u126 126),Z1024,Z1024⟩,⟨(R Z1885 u104 104),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u56 Z2853 56),(R (R Z7791 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z270,Z4220,Z270,Z270⟩,⟨(R u87 Z1185 87),(R Z5177 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6978,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z446 65),(R Z4741 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R Z5371 u126 126),Z1349,Z1349⟩,⟨(R u45 Z2336 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3465⟩,⟨⟨(R u80 Z755 80),(R (R Z4904 u76 76) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1659 80),Z5742,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2616 113),(R Z7647 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,(R Z5075 u78 78),Z1041,Z1041⟩,⟨Z1943,Z6781,Z1943,Z1943⟩,⟨Z2946,(R (R Z7841 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z300,Z4430,Z300,Z300⟩,⟨Z1212,Z5215,Z1212,Z1212⟩,⟨(R u43 Z2211 43),(R Z7025 u104 104),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3317⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4766 u78 78) u126 126),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1466,(R Z5462 u126 126),Z1466,Z1466⟩,⟨(R u49 Z2505 49),(R (R Z7454 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3522⟩,⟨⟨Z883,(R Z4927 u76 76),Z883,Z883⟩,⟨Z1755,Z5790,Z1755,Z1755⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7673 u104 104),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z4964 u76 76) u126 126),Z934,Z934⟩,⟨(R u107 Z1815 107),Z6319,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2749 56),(R (R (R (R Z7735 u28 28) u30 30) u94 94) u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z186,(R (R Z4116 u76 76) u126 126),Z186,Z186⟩,⟨Z1107,(R Z5119 u78 78),Z1107,Z1107⟩,⟨Z2006,(R (R (R Z6850 u30 30) u94 94) u104 104),Z2006,Z2006⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z357,Z4555,Z357,Z357⟩,⟨Z1254,Z5270,Z1254,Z1254⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7158 u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3384⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4811 u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u27 Z1573 27),(R Z5606 u126 126),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2527 49),(R (R Z7525 u28 28) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R Z5012 u76 76),Z1005,Z1005⟩,⟨Z1860,(R (R (R Z6535 u28 28) u30 30) u94 94),Z1860,Z1860⟩,⟨Z2830,(R (R (R Z7776 u30 30) u94 94) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z237 65),(R Z4160 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),(R (R Z5155 u78 78) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u56 Z2055 56),(R (R Z6908 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u109 Z3151 109)⟩,⟨⟨Z385,Z4652,Z385,Z385⟩,⟨Z1316,Z5318,Z1316,Z1316⟩,⟨(R u45 Z2310 45),(R (R Z7261 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3437⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4861,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,⟨Z2574,(R (R Z7597 u30 30) u94 94),Z2574,Z2574⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3997,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1028,(R Z5057 u78 78),Z1028,Z1028⟩,⟨(R Z1889 u104 104),Z6674,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R Z7795 u30 30) u64 64) u94 94),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z277,(R Z4245 u126 126),Z277,Z277⟩,⟨(R u87 Z1189 87),Z5193,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2176,(R (R Z6995 u28 28) u104 104),Z2176,Z2176⟩,Z3242⟩,⟨⟨Z460,(R Z4745 u76 76),Z460,Z460⟩,⟨(R Z1356 u94 94),Z5375,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7414 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R (R Z4910 u76 76) u78 78),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1669,(R Z5759 u126 126),Z1669,Z1669⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7653 u30 30) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3707⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,⟨Z1067,(R Z5081 u78 78),Z1067,Z1067⟩,⟨Z1964,Z6788,Z1964,Z1964⟩,⟨(R u60 Z2959 60),(R Z7851 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4462 u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u56 Z1216 56),Z5237,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7052 u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3323⟩,⟨⟨(R Z510 u78 78),Z4771,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1489 u30 30),Z5467,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2509 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩,⟨⟨Z905,(R Z4931 u76 76),Z905,Z905⟩,⟨Z1770,Z5827,Z1770,Z1770⟩,⟨(R u49 Z2688 49),(R (R Z7677 u64 64) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z969 87),(R Z4982 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1833,(R (R Z6366 u30 30) u94 94),Z1833,Z1833⟩,⟨Z2779,(R (R (R Z7739 u28 28) u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z191 u76 76),(R Z4129 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1122,(R Z5126 u78 78),Z1122,Z1122⟩,⟨Z2020,(R (R Z6854 u30 30) u94 94),Z2020,Z2020⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z365,Z4565,Z365,Z365⟩,⟨(R u27 Z1267 27),Z5279,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2270 107),(R (R Z7193 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3392⟩,⟨⟨(R u45 Z631 45),Z4832,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1579 27),(R Z5615 u126 126),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2531 49),(R (R Z7534 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,(R (R Z5019 u76 76) u126 126),Z1016,Z1016⟩,⟨Z1866,(R (R Z6574 u30 30) u94 94),Z1866,Z1866⟩,⟨(R Z2834 u120 120),(R (R (R Z7783 u30 30) u94 94) u104 104),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z249,(R (R Z4182 u78 78) u126 126),Z249,Z249⟩,⟨(R u87 Z1176 87),(R (R Z5163 u78 78) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u56 Z2065 56),Z6942,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u80 Z393 80),Z4692,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1335,Z5326,Z1335,Z1335⟩,⟨(R u109 Z2323 109),(R Z7271 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3454⟩,⟨⟨Z724,Z4870,Z724,Z724⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5719,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4007,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R Z5063 u78 78),Z1032,Z1032⟩,⟨(R u45 Z1899 45),Z6713,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2902 49),(R Z7817 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z289,Z4270,Z289,Z289⟩,⟨(R u87 Z1194 87),Z5199,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2195,(R (R Z7004 u30 30) u94 94),Z2195,Z2195⟩,Z3250⟩,⟨⟨Z472,(R Z4752 u78 78),Z472,Z472⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5384,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112),(R Z7428 u104 104),(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4914 u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5766 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2647 56),(R (R Z7657 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3713⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,⟨Z1076,(R Z5089 u78 78),Z1076,Z1076⟩,⟨Z1969,Z6801,Z1969,Z1969⟩,Z2971⟩,⟨⟨Z333,Z4514,Z333,Z333⟩,⟨(R u56 Z1220 56),Z5241,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u107 Z2230 107),(R (R Z7098 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3328⟩,⟨⟨(R u43 Z519 43),(R Z4782 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1504,Z5480,Z1504,Z1504⟩,⟨(R u113 Z2513 113),(R Z7468 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3559⟩,⟨⟨Z920,(R Z4939 u76 76),Z920,Z920⟩,⟨Z1775,(R Z5862 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2712 113),(R Z7681 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R Z4950 u76 76) u126 126),Z926,Z926⟩,⟨Z1781,(R Z6130 u28 28),Z1781,Z1781⟩,⟨(R u113 Z2720 113),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z165,(R Z4072 u76 76),Z165,Z165⟩,⟨Z1095,(R Z5095 u78 78),Z1095,Z1095⟩,⟨(R (R Z1990 u104 104) u110 110),Z6824,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z344,Z4532,Z344,Z344⟩,⟨(R u87 Z1230 87),Z5260,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2239 107),(R (R Z7131 u28 28) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3357⟩,⟨⟨(R u107 Z556 107),Z4790,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1513 u94 94),(R Z5497 u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z992,(R Z5002 u76 76),Z992,Z992⟩,⟨Z1847,(R Z6469 u104 104),Z1847,Z1847⟩,⟨(R Z2785 u126 126),(R (R Z7756 u28 28) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4145 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,(R Z5142 u78 78),Z1131,Z1131⟩,⟨(R (R Z2044 u104 104) u111 111),Z6875,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z377 u16 16),(R Z4584 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1301 u91 91),Z5292,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 Z2300 45),Z7234,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3415⟩,⟨⟨(R u109 Z660 109),Z4851,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u27 Z1591 27),Z5632,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2552 113),(R Z7552 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z5030 u76 76),Z1021,Z1021⟩,⟨Z1879,(R (R Z6586 u30 30) u94 94),Z1879,Z1879⟩,⟨(R u56 Z2847 56),(R (R Z7788 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z267,Z4212,Z267,Z267⟩,⟨(R u87 Z1182 87),(R Z5171 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6973 u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4736 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z5363,Z1343,Z1343⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7292 u64 64),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3462⟩,⟨⟨(R u80 Z751 80),(R Z4892 u126 126),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1656,Z5732,Z1656,Z1656⟩,⟨(R u113 Z2612 113),(R (R (R Z7643 u28 28) u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,(R (R Z5071 u78 78) u126 126),Z1037,Z1037⟩,⟨(R u109 Z1925 109),(R (R Z6739 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2934 113),(R Z7835 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4347,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1199 87),Z5212,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2204 u110 110),(R Z7022 u104 104),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3263 u111 111)⟩,⟨⟨Z484,(R Z4759 u78 78),Z484,Z484⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R Z5417 u126 126),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u49 Z2495 49),(R (R Z7447 u28 28) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R Z5777 u126 126),Z1731,Z1731⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7666 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z4958 u76 76),Z931,Z931⟩,⟨(R u43 Z1801 43),(R Z6310 u28 28),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2734,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z179,(R Z4088 u76 76),Z179,Z179⟩,⟨Z1101,(R Z5116 u78 78),Z1101,Z1101⟩,⟨(R (R Z1995 u104 104) u110 110),(R (R Z6847 u28 28) u64 64),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,(R u107 Z3042 107)⟩,⟨⟨Z353,Z4552,Z353,Z353⟩,⟨Z1238,Z5267,Z1238,Z1238⟩,⟨(R u43 Z2244 43),(R (R Z7141 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3375⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4798,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1517 u94 94),Z5599,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2524 49),Z7507,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z5006 u76 76),Z999,Z999⟩,⟨Z1856,(R (R Z6498 u30 30) u94 94),Z1856,Z1856⟩,⟨Z2827,(R (R Z7768 u28 28) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z227 65),(R Z4150 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5149 u78 78),Z1140,Z1140⟩,⟨Z2050,(R (R Z6892 u30 30) u94 94),Z2050,Z2050⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z381 80),Z4627,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1306 u91 91),(R Z5312 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2307 45),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3433⟩,⟨⟨Z689,Z4858,Z689,Z689⟩,⟨(R u87 Z1607 87),(R Z5652 u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2556 113),(R Z7572 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R (R Z5045 u76 76) u126 126),Z1025,Z1025⟩,⟨(R Z1886 u104 104),(R Z6654 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u56 Z2856 56),(R (R Z7792 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z271,Z4224,Z271,Z271⟩,⟨(R u87 Z1186 87),(R (R Z5181 u78 78) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6981 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3238⟩,⟨⟨(R u65 Z449 65),(R Z4742 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,Z5372,Z1353,Z1353⟩,⟨(R u45 Z2337 45),(R Z7405 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩,⟨⟨(R u80 Z758 80),(R (R Z4905 u76 76) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1660,(R Z5752 u126 126),Z1660,Z1660⟩,⟨(R u113 Z2617 113),(R Z7648 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3686⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,⟨Z1042,(R Z5077 u78 78),Z1042,Z1042⟩,⟨Z1955,(R Z6783 u28 28),Z1955,Z1955⟩,⟨(R u60 Z2947 60),Z7843,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z309,Z4446,Z309,Z309⟩,⟨Z1213,Z5216,Z1213,Z1213⟩,⟨(R u43 Z2212 43),(R (R Z7026 u64 64) u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3319⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4767 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1477,Z5464,Z1477,Z1477⟩,⟨(R u113 Z2506 113),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3524⟩,⟨⟨Z894,(R Z4928 u76 76),Z894,Z894⟩,⟨Z1756,(R Z5805 u126 126),Z1756,Z1756⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7674 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R Z4965 u76 76),Z936,Z936⟩,⟨(R u107 Z1818 107),Z6330,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2750 56),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4120 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1108,(R Z5120 u78 78),Z1108,Z1108⟩,⟨Z2015,(R (R Z6851 u30 30) u94 94),Z2015,Z2015⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z359,Z4556,Z359,Z359⟩,⟨(R u27 Z1255 27),Z5271,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2251 43),(R (R Z7162 u64 64) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3385⟩,⟨⟨Z618,Z4812,Z618,Z618⟩,⟨Z1575,Z5608,Z1575,Z1575⟩,⟨(R u49 Z2528 49),(R Z7526 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R Z5013 u76 76),Z1008,Z1008⟩,⟨Z1861,(R Z6538 u28 28),Z1861,Z1861⟩,⟨(R u87 Z2831 87),(R (R Z7777 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4164 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),(R Z5156 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2056,(R (R Z6937 u30 30) u94 94),Z2056,Z2056⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 Z387 80),(R Z4668 u126 126),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1317,Z5320,Z1317,Z1317⟩,⟨(R u45 Z2311 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3439⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4862,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z5711,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2575,(R (R Z7598 u30 30) u94 94),Z2575,Z2575⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z5058 u78 78),Z1029,Z1029⟩,⟨Z1890,Z6677,Z1890,Z1890⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7796 u30 30) u64 64) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z283,(R Z4246 u126 126),Z283,Z283⟩,⟨(R u87 Z1190 87),Z5195,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2177,(R (R Z7001 u30 30) u94 94),Z2177,Z2177⟩,Z3244⟩,⟨⟨Z466,(R (R Z4749 u76 76) u126 126),Z466,Z466⟩,⟨(R Z1358 u94 94),Z5376,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7417 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3495⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z4911 u76 76) u78 78),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u80 Z1670 80),Z5760,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7654 u30 30) u94 94) u104 104),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3708⟩⟩,⟨⟨⟨Z151,(R Z4043 u126 126),Z151,Z151⟩,⟨(R u87 Z1070 87),(R Z5082 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1965,Z6790,Z1965,Z1965⟩,⟨(R u60 Z2960 60),(R Z7852 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4464 u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u56 Z1217 56),Z5238,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2226 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3324⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4773,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1490 u30 30),(R Z5471 u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2510 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩,⟨⟨Z906,(R (R Z4935 u76 76) u126 126),Z906,Z906⟩,⟨Z1771,(R Z5837 u126 126),Z1771,Z1771⟩,⟨(R u49 Z2694 49),Z7678,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z981 87),(R Z4984 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1837,(R (R Z6414 u30 30) u94 94),Z1837,Z1837⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4130 u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1124,(R Z5138 u78 78),Z1124,Z1124⟩,⟨Z2021,(R Z6862 u64 64),Z2021,Z2021⟩,Z3105⟩,⟨⟨Z366,Z4566,Z366,Z366⟩,⟨Z1279,(R Z5283 u126 126),Z1279,Z1279⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z7218 u30 30) u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3394⟩,⟨⟨(R u45 Z633 45),(R Z4836 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1582,Z5616,Z1582,Z1582⟩,⟨(R u49 Z2532 49),(R (R Z7535 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,(R Z5020 u76 76),Z1017,Z1017⟩,⟨Z1867,(R (R (R Z6577 u30 30) u94 94) u104 104),Z1867,Z1867⟩,⟨(R u56 Z2841 56),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z258,(R (R Z4184 u78 78) u126 126),Z258,Z258⟩,⟨(R u87 Z1177 87),(R Z5164 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u56 Z2068 56),(R (R Z6950 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 Z396 80),(R Z4729 u126 126),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1336,Z5342,Z1336,Z1336⟩,⟨(R u109 Z2324 109),Z7276,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455⟩,⟨⟨(R Z746 u16 16),Z4876,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5723 u126 126),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,(R Z5064 u78 78),Z1033,Z1033⟩,⟨(R u45 Z1904 45),Z6719,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2921 113),(R Z7818 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,Z4273,Z292,Z292⟩,⟨(R u87 Z1195 87),Z5200,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2196,(R (R Z7005 u30 30) u94 94),Z2196,Z2196⟩,(R Z3258 u111 111)⟩,⟨⟨Z475,(R Z4753 u78 78),Z475,Z475⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5389,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u49 Z2490 49),Z7429,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4915 u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5767,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u60 Z2648 60),(R (R Z7658 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3715⟩⟩,⟨⟨⟨Z159,(R (R Z4052 u76 76) u78 78),Z159,Z159⟩,⟨Z1077,(R Z5091 u78 78),Z1077,Z1077⟩,⟨Z1975,Z6803,Z1975,Z1975⟩,Z2982⟩,⟨⟨(R u87 Z334 87),Z4515,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 Z1221 56),(R Z5245 u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u107 Z2232 107),(R (R Z7109 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3337⟩,⟨⟨(R u43 Z521 43),Z4783,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1506,Z5482,Z1506,Z1506⟩,⟨(R u113 Z2514 113),(R Z7474 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3560⟩,⟨⟨Z921,(R Z4941 u76 76),Z921,Z921⟩,⟨Z1776,Z5899,Z1776,Z1776⟩,⟨(R u113 Z2713 113),Z7682,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R Z4951 u76 76),Z927,Z927⟩,⟨Z1782,(R (R Z6134 u30 30) u94 94),Z1782,Z1782⟩,⟨(R u113 Z2725 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z173,(R Z4078 u76 76),Z173,Z173⟩,⟨Z1096,(R Z5096 u78 78),Z1096,Z1096⟩,⟨(R (R Z1991 u104 104) u110 110),(R (R Z6830 u30 30) u94 94),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u87 Z345 87),(R Z4545 u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1232 87),Z5261,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2240 107),(R (R Z7138 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3359⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4792,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1514 u94 94),Z5498,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2519 113),(R Z7502 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R Z5003 u76 76),Z993,Z993⟩,⟨Z1849,(R Z6470 u104 104),Z1849,Z1849⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7758 u28 28) u64 64) u104 104),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4146 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R (R Z5146 u78 78) u126 126),Z1133,Z1133⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z6877 u64 64),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z378 u16 16),Z4600,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1302 u91 91),(R Z5296 u126 126),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 Z2301 45),(R Z7237 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3417⟩,⟨⟨(R u109 Z663 109),Z4852,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1600 87),(R Z5636 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2553 113),Z7557,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R (R Z5034 u76 76) u126 126),Z1022,Z1022⟩,⟨Z1883,(R (R Z6590 u30 30) u94 94),Z1883,Z1883⟩,⟨(R u56 Z2850 56),(R (R Z7789 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z268,Z4217,Z268,Z268⟩,⟨(R u87 Z1183 87),(R Z5172 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6976 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4738 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5364,Z1347,Z1347⟩,⟨(R u45 Z2334 45),Z7399,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩,⟨⟨(R u80 Z752 80),Z4893,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1657 80),(R Z5736 u126 126),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2613 113),(R Z7644 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R Z5072 u78 78),Z1038,Z1038⟩,⟨(R u109 Z1931 109),(R (R Z6755 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2937 113),(R (R Z7836 u64 64) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4367,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1200 87),Z5213,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2205,(R Z7023 u104 104),Z2205,Z2205⟩,(R u112 Z3300 112)⟩,⟨⟨Z495,(R Z4761 u78 78),Z495,Z495⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5437,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u49 Z2499 49),(R Z7448 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,Z5778,Z1742,Z1742⟩,⟨(R Z2677 u120 120),Z7668,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z4959 u76 76),Z932,Z932⟩,⟨(R u43 Z1802 43),(R (R Z6314 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2736 56),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z180,(R Z4096 u76 76),Z180,Z180⟩,⟨Z1102,(R Z5117 u78 78),Z1102,Z1102⟩,⟨Z2002,(R (R Z6848 u30 30) u94 94),Z2002,Z2002⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z354,Z4553,Z354,Z354⟩,⟨Z1239,Z5268,Z1239,Z1239⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7143 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3378⟩,⟨⟨(R Z589 u28 28),Z4803,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1518,Z5601,Z1518,Z1518⟩,⟨(R u49 Z2525 49),Z7508,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1001,(R (R Z5010 u76 76) u126 126),Z1001,Z1001⟩,⟨Z1858,(R (R (R Z6533 u28 28) u30 30) u94 94),Z1858,Z1858⟩,⟨(R u87 Z2828 87),(R (R Z7772 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4152 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1142 u94 94),(R Z5150 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2052 56),(R Z6895 u104 104),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3147 109)⟩,⟨⟨Z382,Z4628,Z382,Z382⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨(R u45 Z2308 45),(R Z7255 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3434⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4859,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1612 87),Z5708,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2557 113),(R (R Z7579 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,⟨Z1026,(R Z5046 u76 76),Z1026,Z1026⟩,⟨Z1887,(R Z6657 u104 104),Z1887,Z1887⟩,⟨(R u56 Z2859 56),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z273,Z4230,Z273,Z273⟩,⟨(R u87 Z1187 87),(R Z5182 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,(R (R Z6983 u30 30) u94 94),Z2155,Z2155⟩,Z3239⟩,⟨⟨Z455,(R Z4743 u76 76),Z455,Z455⟩,⟨(R Z1354 u94 94),Z5373,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2338 45),Z7406,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3488⟩,⟨⟨(R Z776 u111 111),(R (R Z4906 u76 76) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u80 Z1661 80),Z5754,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨Z2626,(R Z7650 u28 28),Z2626,Z2626⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨(R Z1063 u23 23),(R Z5078 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1956,(R (R Z6784 u30 30) u94 94),Z1956,Z1956⟩,⟨(R u60 Z2957 60),(R Z7847 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z315,Z4447,Z315,Z315⟩,⟨(R u56 Z1214 56),(R Z5220 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u43 Z2214 43),Z7031,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3321⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4768,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1483,Z5465,Z1483,Z1483⟩,⟨(R u113 Z2507 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩,⟨⟨Z896,(R Z4929 u76 76),Z896,Z896⟩,⟨Z1768,Z5806,Z1768,Z1768⟩,⟨Z2681,(R Z7675 u104 104),Z2681,Z2681⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u23 23),(R Z4980 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1819 107),Z6334,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2754,(R (R (R Z7737 u28 28) u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z189 u76 76),(R Z4124 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1111,(R Z5121 u78 78),Z1111,Z1111⟩,⟨Z2017,(R (R Z6852 u30 30) u94 94),Z2017,Z2017⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨Z360,Z4558,Z360,Z360⟩,⟨(R u27 Z1257 27),(R Z5275 u126 126),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7166 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3388⟩,⟨⟨(R u45 Z622 45),Z4827,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1576,Z5609,Z1576,Z1576⟩,⟨(R u49 Z2529 49),(R (R Z7532 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1014 u28 28),(R Z5014 u76 76),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1862,(R (R Z6545 u28 28) u104 104),Z1862,Z1862⟩,⟨(R u87 Z2832 87),(R (R Z7778 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z244,(R Z4166 u78 78),Z244,Z244⟩,⟨(R Z1147 u94 94),(R Z5158 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u56 Z2059 56),Z6939,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z390 80),(R Z4686 u126 126),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1327,Z5321,Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3451⟩,⟨⟨(R Z696 u30 30),(R Z4866 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1621 u91 91),(R Z5715 u126 126),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2579 49),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R Z5060 u78 78),Z1030,Z1030⟩,⟨(R u45 Z1892 45),Z6682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7806 u104 104),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z285,(R Z4248 u126 126),Z285,Z285⟩,⟨(R u87 Z1192 87),Z5197,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2178,(R (R Z7002 u30 30) u94 94),Z2178,Z2178⟩,Z3246⟩,⟨⟨Z470,(R Z4750 u76 76),Z470,Z470⟩,⟨(R Z1359 u94 94),(R Z5380 u126 126),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7424 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3496⟩,⟨⟨(R u112 (R u80 Z823 80) 112),(R (R Z4912 u76 76) u78 78),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R u80 Z1671 80),Z5761,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7655 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3710⟩⟩,⟨⟨⟨Z152,(R Z4044 u126 126),Z152,Z152⟩,⟨(R u87 Z1071 87),(R (R Z5086 u78 78) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1966,Z6794,Z1966,Z1966⟩,(R u60 Z2962 60)⟩,⟨⟨(R u87 Z329 87),Z4466,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1218,Z5239,Z1218,Z1218⟩,⟨(R u107 Z2228 107),(R Z7076 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3325⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨(R Z1491 u30 30),Z5475,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2511 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3555⟩,⟨⟨Z907,(R Z4936 u76 76),Z907,Z907⟩,⟨Z1772,(R Z5841 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2700 49),Z7679,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u91 91),(R Z4985 u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1840,(R (R Z6458 u30 30) u94 94),Z1840,Z1840⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7742 u28 28) u104 104),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4131 u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1125,(R Z5139 u78 78),Z1125,Z1125⟩,⟨Z2022,(R Z6869 u104 104),Z2022,Z2022⟩,(R u45 Z3108 45)⟩,⟨⟨Z369,Z4567,Z369,Z369⟩,⟨Z1286,Z5286,Z1286,Z1286⟩,⟨(R u45 Z2297 45),Z7225,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3395⟩,⟨⟨(R u45 Z634 45),Z4837,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u27 Z1584 27),Z5619,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2549 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R Z5022 u76 76),Z1018,Z1018⟩,⟨Z1873,(R (R (R Z6578 u30 30) u94 94) u104 104),Z1873,Z1873⟩,⟨(R u56 Z2843 56),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z261,(R Z4188 u78 78),Z261,Z261⟩,⟨(R u87 Z1178 87),(R Z5165 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2071 u48 48),Z6955,(R Z2071 u48 48),(R Z2071 u48 48)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z402 u104 104),(R Z4732 u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1337,Z5343,Z1337,Z1337⟩,⟨(R u109 Z2325 109),(R Z7278 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨(R Z747 u16 16),Z4877,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5726,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z5065 u78 78),Z1034,Z1034⟩,⟨(R u45 Z1905 45),(R (R Z6722 u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2924 113),(R Z7826 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4274,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1196 87),Z5202,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2201,(R (R Z7006 u30 30) u94 94),Z2201,Z2201⟩,(R Z3260 u111 111)⟩,⟨⟨Z478,(R Z4755 u78 78),Z478,Z478⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5391,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u49 Z2491 49),Z7430,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4919 u76 76) u78 78) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5768,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2664,(R (R (R Z7659 u30 30) u64 64) u94 94),Z2664,Z2664⟩,Z3716⟩⟩,⟨⟨⟨Z160,(R Z4054 u76 76),Z160,Z160⟩,⟨(R u87 Z1082 87),(R Z5092 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1976,(R (R Z6809 u30 30) u94 94),Z1976,Z1976⟩,Z2992⟩,⟨⟨(R u87 Z336 87),Z4516,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1222 u23 23),Z5246,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2233 107),(R Z7112 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3339⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4784,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1507,Z5487,Z1507,Z1507⟩,⟨(R u113 Z2515 113),(R Z7476 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨Z922,(R Z4942 u76 76),Z922,Z922⟩,⟨Z1778,(R (R Z5994 u30 30) u94 94),Z1778,Z1778⟩,⟨(R u113 Z2714 113),Z7683,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29647 ok29647)
