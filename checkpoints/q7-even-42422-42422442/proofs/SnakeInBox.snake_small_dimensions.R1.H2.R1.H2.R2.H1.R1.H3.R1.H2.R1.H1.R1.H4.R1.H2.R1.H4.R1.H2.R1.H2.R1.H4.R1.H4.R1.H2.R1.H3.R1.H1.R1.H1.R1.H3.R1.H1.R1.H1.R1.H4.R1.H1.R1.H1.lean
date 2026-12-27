import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21352 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139650057355316) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 8781289767206029213708) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079633) (lf 801734199945347114) (lf 16175079633) (lf 16175079633)) (lf 2056315)) (node (node (lf 11476885643) (lf 139653010145376) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 747685508603494414) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827019) (lf 129754989428796) (lf 1827019) (lf 1827019)) (lf 3260709)) (node (node (lf 10671562903) (lf 116011094507580) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472885) (lf 9932570644) (lf 139101174472885) (lf 139101174472885)) (lf 15638241445) (lf 3449251)) (node (node (lf 10773348923201055662084) (lf 14161510460) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729259970569) (lf 882808891795603516) (lf 57729259970569) (lf 57729259970569)) (lf 16980484325) (lf 139648580960286))) (node (node (node (lf 2483134469) (lf 113263120072776) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1044923083876270092) (lf 97318390243469) (lf 97318390243469)) (node (lf 729159) (lf 97868346490930) (lf 729159) (lf 729159)) (lf 139105000063196)) (node (node (lf 927828394254614662) (lf 1044957718224109576) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987297813) (lf 7010609502809062080526) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843421) (lf 15838642284) (lf 1843421) (lf 1843421)) (lf 3408193)) (node (node (lf 84122774184073) (lf 1004396186532397094) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 846766900637040676) (lf 8523341879) (lf 8523341879)) (lf 15503777959) (lf 86871619387416)) (node (node (lf 3691323431) (lf 720652915320127496) (lf 3691323431) (lf 3691323431)) (node (lf 14027415749) (lf 15973220462) (lf 14027415749) (lf 14027415749)) (lf 140203773485263) (lf 105564391079976))) (node (node (node (lf 4764803079) (lf 1966192) (lf 4764803079) (lf 4764803079)) (node (lf 7449436199) (lf 8707628891700623392780) (lf 7449436199) (lf 7449436199)) (node (lf 1827015) (lf 1062953977476120638) (lf 1827015) (lf 1827015)) (lf 1148553160883421374)) (node (node (lf 3422773267) (lf 1062965519932293132) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 936836693356052500) (lf 105015642841255) (lf 105015642841255)) (lf 1585320401457348696) (lf 3424597)) (node (node (lf 86871821664394) (lf 1071979318270083114) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926223011896) (lf 801734202898137130) (lf 175926223011896) (lf 175926223011896)) (lf 1080992019110461608) (lf 100065759117336)) (node (node (lf 57727112241161) (lf 801728703729385480) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298741900) (lf 846766893926121508) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 132507192107217) (lf 98967589650476))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (node (lf 131954281685160) (lf 7674692288364302270476) (lf 131954281685160) (lf 131954281685160)) (node (lf 14564368537) (lf 11946328114) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 99516071190661) (lf 116009215361044) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 765693308298412052) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 3178857)) (node (node (lf 8191075032088930599054) (lf 130856850423918) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369576645) (lf 129754184548460) (lf 15369576645) (lf 15369576645)) (lf 1941613) (lf 123155503644696)) (node (node (lf 1044928033423917192) (lf 1044931879700856840) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 1044931881714122790) (lf 5436465225) (lf 5436465225)) (lf 68727329300565) (lf 100067638165556)))) (node (node (node (node (lf 1106053) (lf 138550679928886) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 666609714423037964) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745107) (lf 7010609518202224869418) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 106507) (lf 139654889193596) (lf 106507) (lf 106507)) (node (lf 29140480991253) (lf 6936723447322287325198) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 8560172060188781084734) (lf 2056403) (lf 2056403)) (lf 3211559)) (node (node (lf 12282159251) (lf 1728672) (lf 12282159251) (lf 12282159251)) (node (lf 138551351550132) (lf 107762072190996) (lf 138551351550132) (lf 138551351550132)) (lf 1062977070777794724) (lf 3391869)) (node (node (lf 95119098552453) (lf 14966833214) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035269) (lf 103364831379516) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 9298059819944828796958))) (node (node (node (lf 9463472261) (lf 138551887888456) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 10738565132) (lf 130304007577741) (lf 130304007577741)) (node (lf 974919) (lf 127555160834104) (lf 974919) (lf 974919)) (lf 1139548160517701820)) (node (node (lf 927828394254614662) (lf 1004380791624548364) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996881045) (lf 104463134605326) (lf 103915996881045) (lf 103915996881045)) (lf 2072797) (lf 3547567)) (node (node (lf 119307817394313) (lf 950362886608748582) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200686117047) (lf 765703206855852070) (lf 140200686117047) (lf 140200686117047)) (lf 62129453998121) (lf 9297870665461944008728)) (node (node (lf 127005875298439) (lf 5460875831733246869512) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906513093) (lf 7010528450110397169700) (lf 15906513093) (lf 15906513093)) (lf 1080995317913796814) (lf 1376296))) (node (node (node (lf 11208351879) (lf 2080894) (lf 11208351879) (lf 11208351879)) (node (lf 4228177935) (lf 846773496364630028) (lf 4228177935) (lf 4228177935)) (node (lf 1630359) (lf 13960085584) (lf 1630359) (lf 1630359)) (lf 3326211)) (node (node (lf 10403111059) (lf 116009215311886) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 87970863284244) (lf 105015642742935) (lf 105015642742935)) (lf 123709622460577) (lf 3440987)) (node (node (lf 1279072873453092876) (lf 14161412152) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115557105825) (lf 882798996190953514) (lf 106115557105825) (lf 106115557105825)) (lf 7315742763) (lf 123155503644696)) (node (node (lf 57728185999369) (lf 1044923083607834632) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 7674692301558441803812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057856689) (lf 109962706092076))) (node (node (node (lf 900803497552822404) (lf 138551887888456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1378164161628233746) (lf 103363488743436) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 761931) (lf 13153894456) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 810731505810817156) (lf 1062965520469164052) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 846773496901500948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876069) (lf 3178861)) (node (node (lf 8191210140077751713934) (lf 1062965522482430002) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404100) (lf 97867272749106) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13429734148749317144620) (lf 92369580261406)) (node (node (lf 1342130966025822218) (lf 103363220307976) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 62128917192777) (lf 103365233573926) (lf 62128917192777) (lf 62128917192777)) (lf 13724904574675183108148) (lf 113261777895476)))) (node (node (node (node (lf 1204359) (lf 9298086854736732602422) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 747685508469276684) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327135043605) (lf 103365502009386) (lf 64327135043605) (lf 64327135043605)) (lf 1144052860663513322)) (node (node (lf 1171471) (lf 1004392885984198664) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 96766553161742) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956932425629850) (lf 127556100358206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457327)) (node (node (lf 1253401) (lf 116010289233956) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 129752305074196) (lf 1564735) (lf 1564735)) (lf 6912794663) (lf 3506557)) (node (node (lf 99517413499013) (lf 1062977070374420584) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 12751994942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523735147) (lf 123155906297886))) (node (node (node (lf 10000375941) (lf 1687630) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 8707601870102859120652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777875) (lf 855787295105073212) (lf 1777875) (lf 1777875)) (lf 14093884496544365527102)) (node (node (lf 5435924489) (lf 1004396184787566604) (lf 5435924489) (lf 5435924489)) (node (lf 103366241058964) (lf 130851414065166) (lf 103366241058964) (lf 103366241058964)) (lf 778271) (lf 3260741)) (node (node (lf 972861642219094152) (lf 1071979318001647654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139650863194270) (lf 846768000148668454) (lf 139650863194270) (lf 139650863194270)) (lf 13282128667113555558440) (lf 94568200896536)) (node (node (lf 1035927981128999046) (lf 7674485120582419595272) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906611397) (lf 96768029556772) (lf 15906611397) (lf 15906611397)) (lf 1974385) (lf 8855301938875533361192))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (node (lf 1360147564766478350) (lf 1062946278478807052) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 6510288981) (lf 15839133804) (lf 6510288981) (lf 6510288981)) (lf 3326217)) (node (node (lf 3556974613) (lf 1004396184921784334) (lf 3556974613) (lf 3556974613)) (node (lf 1107989974220161174) (lf 738671706507608084) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1013431976714698912) (lf 3440993)) (node (node (lf 1302559) (lf 122608298623038) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 93469226729514) (lf 869299194305052832) (lf 869299194305052832)) (lf 15906726091) (lf 7379562404179991855128)) (node (node (lf 97318121824393) (lf 6936714436824497684488) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532684431) (lf 8707718976887310499876) (lf 131405532684431) (lf 131405532684431)) (lf 1085498367919390896) (lf 138550008840236))) (node (node (node (lf 2885787659) (lf 9298239990318203011150) (lf 2885787659) (lf 2885787659)) (node (lf 133053122248883) (lf 127552744914956) (lf 133053122248883) (lf 133053122248883)) (node (lf 614427) (lf 950328) (lf 614427) (lf 614427)) (lf 3359007)) (node (node (lf 954862087049461892) (lf 116009618112550) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 11812372500) (lf 4362575917) (lf 4362575917)) (lf 7047258149) (lf 3285391)) (node (node (lf 123708011454617) (lf 129757338239032) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 11946688562) (lf 15503794375) (lf 15503794375)) (lf 16980484331) (lf 98966650126366)) (node (node (lf 128654404575370) (lf 107761266884616) (lf 128654404575370) (lf 128654404575370)) (node (lf 14027448521) (lf 846773498377895978) (lf 14027448521) (lf 14027448521)) (lf 8523800679) (lf 139650057355316)))) (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 87970325921804) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117540287063797563540) (lf 114360618450986) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020088513050138345532)) (node (node (lf 5301854223) (lf 74772361183240) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864341) (lf 1062946278613024782) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369941) (lf 130855037943876) (lf 8389369941) (lf 8389369941)) (lf 3277113)) (node (node (lf 10330573028832560988180) (lf 1044957720103157796) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 765702107344224292) (lf 4362592287) (lf 4362592287)) (lf 15638257831) (lf 3473791)) (node (node (lf 1026915284316102788) (lf 15839518828) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8560262142083443753096) (lf 13959954512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203907735787) (lf 94569274638376))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 792727002301153292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777815) (lf 1062952877964492860) (lf 1777815) (lf 1777815)) (lf 140204578824383)) (node (node (lf 149538950201352) (lf 122604942196748) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638441930791) (lf 96767761874964) (lf 34638441930791) (lf 34638441930791)) (lf 1826975) (lf 3359055)) (node (node (lf 253979) (lf 1004406082405629994) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 1062940782262845478) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789388457) (lf 7600869289869380583448)) (node (node (lf 22542605918217) (lf 738678308946083848) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280788394124) (lf 11812503588) (lf 990906280788394124) (lf 990906280788394124)) (lf 62129722695761) (lf 9298059825442386935848))) (node (node (node (lf 4899282953) (lf 9298086860234290741312) (lf 4899282953) (lf 4899282953)) (node (lf 132504104607913) (lf 97865930522636) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288921) (lf 11945836594) (lf 6510288921) (lf 6510288921)) (lf 3522833)) (node (node (lf 5704687637) (lf 1004407180038225934) (lf 5704687637) (lf 5704687637)) (node (lf 31339772813337) (lf 792727002838024212) (lf 31339772813337) (lf 31339772813337)) (lf 1594336947366314084) (lf 3539297)) (node (node (lf 10551960982613777367054) (lf 127557510234216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1459221259681832964) (lf 103365905481788) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16040943787) (lf 113259898847256)) (node (node (lf 128104447385737) (lf 93467615510536) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 6936741474914936373286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880243) (lf 113261241024556))) (node (node (node (lf 11476770955) (lf 123159530176596) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 792714907807285262) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 107764756545596) (lf 1810643) (lf 1810643)) (lf 3490079)) (node (node (lf 3691192343) (lf 14966718624) (lf 3691192343) (lf 3691192343)) (node (lf 8389107765) (lf 97866467393556) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3195253)) (node (node (lf 123158188531864) (lf 1044951124644003900) (lf 123158188531864) (lf 123158188531864)) (node (lf 1035941177416278150) (lf 127554087092280) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507057823917) (lf 105563719991326)) (node (node (lf 24741897609229) (lf 130851011411976) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 1062946280492073002) (lf 132505178595529) (lf 132505178595529)) (lf 17114783975) (lf 113261777895476))))) (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 720657313635139596) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353737) (lf 846770192461004842) (lf 132506252353737) (lf 132506252353737)) (lf 8523849851)) (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 96767761825806) (lf 33538661834789) (lf 33538661834789)) (node (lf 2056415) (lf 130854501072956) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 10268893319) (lf 129756533358700) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472877) (lf 8707709960891962720276) (lf 139101174472877) (lf 139101174472877)) (lf 15906676933) (lf 3187075)) (node (node (lf 10773348927599102173188) (lf 14966816828) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 57729796874249) (lf 936852087324147772) (lf 57729796874249) (lf 57729796874249)) (lf 15906676909) (lf 9298023791147809767454))) (node (node (node (lf 4630618117) (lf 123158724870216) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1062937482385784844) (lf 130304007577765) (lf 130304007577765)) (node (lf 974937) (lf 97868346982450) (lf 974937) (lf 974937)) (lf 139105000063164)) (node (node (lf 113259295359110) (lf 1062965519663857672) (lf 113259295359110) (lf 113259295359110)) (node (lf 103915996995749) (lf 7674692289463813898254) (lf 103915996995749) (lf 103915996995749)) (node (lf 16980386013) (lf 15972860014) (lf 16980386013) (lf 16980386013)) (lf 3440961)) (node (node (lf 88520954912905) (lf 116010289250342) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672799) (lf 1062939682751217700) (lf 69823216672799) (lf 69823216672799)) (lf 9076870068535266164902) (lf 7600770210677578252312)) (node (node (lf 10847144912192706764806) (lf 792710509358055432) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14027415693) (lf 1310836) (lf 14027415693) (lf 14027415693)) (lf 140203773452495) (lf 113260972589096))) (node (node (node (lf 2617368583) (lf 138554572243056) (lf 2617368583) (lf 2617368583)) (node (lf 4228210703) (lf 93467883945996) (lf 4228210703) (lf 4228210703)) (node (lf 2023647) (lf 12752126014) (lf 2023647) (lf 2023647)) (lf 9408965512754617893054)) (node (node (lf 10134659219) (lf 1071979316256817164) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 1044923084413141012) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457348688) (lf 3473749)) (node (node (lf 4093861901) (lf 14161362986) (lf 4093861901) (lf 4093861901)) (node (lf 106115691421873) (lf 93469226237994) (lf 106115691421873) (lf 106115691421873)) (lf 1080992019110232232) (lf 9297978751853001097240)) (node (node (lf 31338833158153) (lf 87970057486344) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 90167738564644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107185) (lf 100067101294636))) (node (node (node (lf 92919001325701) (lf 9372081002112122585152) (lf 92919001325701) (lf 92919001325701)) (node (lf 1080969475564863656) (lf 8560136003903971360780) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101272265) (lf 1062952873400696888) (lf 15101272265) (lf 15101272265)) (lf 3522841)) (node (node (lf 117108257235077) (lf 116010289102868) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 93468420816916) (lf 31339638497305) (lf 31339638497305)) (lf 1990887) (lf 3211625)) (node (node (lf 8191210140627843104918) (lf 14161412212) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495621) (lf 130853696176238) (lf 13490495621) (lf 13490495621)) (lf 68727060930667) (lf 131951596797976)) (node (node (lf 1044931881915957384) (lf 1062946278210371592) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 1062946280223637542) (lf 62128917192783) (lf 62128917192783)) (lf 68727329169461) (lf 7379517383576880857140)))) (node (node (node (node (lf 1138821) (lf 139650191573046) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 666609718449569804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1990867) (lf 7231970447087142141994) (lf 1990867) (lf 1990867)) (lf 16980599019)) (node (node (lf 106501) (lf 1004379691844468744) (lf 106501) (lf 106501)) (node (lf 64324987412517) (lf 91268994875406) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 107764890763326) (lf 1728667) (lf 1728667)) (lf 3260711)) (node (node (lf 10671546503) (lf 1826976) (lf 10671546503) (lf 10671546503)) (node (lf 138551351550124) (lf 114359142055956) (lf 138551351550124) (lf 138551351550124)) (lf 1892455) (lf 3416479)) (node (node (lf 125905692598437) (lf 1062965523690389572) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455598217) (lf 12617777212) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799) (lf 113260301500446))) (node (node (node (lf 10000343173) (lf 139651399532616) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 6272631652368769122316) (lf 103915460010125) (lf 103915460010125)) (node (lf 581655) (lf 129754184122424) (lf 581655) (lf 581655)) (lf 139104060407996)) (node (node (lf 1006739465) (lf 116009215295500) (lf 1006739465) (lf 1006739465)) (node (lf 846776247694688404) (lf 114358739402766) (lf 846776247694688404) (lf 846776247694688404)) (lf 794719) (lf 3178821)) (node (node (lf 720660063086346376) (lf 1004407181648838694) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200686117023) (lf 96768164626470) (lf 140200686117023) (lf 140200686117023)) (lf 13282160193960349040712) (lf 6641584554839210524696)) (node (node (lf 100066833784966) (lf 720654014831771656) (lf 100066833784966) (lf 100066833784966)) (node (lf 14027366541) (lf 8707628904894762926116) (lf 14027366541) (lf 14027366541)) (lf 1144046262788374734) (lf 138549740404776))) (node (node (node (lf 13355835527) (lf 139654889193596) (lf 13355835527) (lf 13355835527)) (node (lf 7449600039) (lf 882802293383659532) (lf 7449600039) (lf 7449600039)) (node (lf 2023575) (lf 15570698344) (lf 2023575) (lf 2023575)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 122606285078542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 10738630676) (lf 135802505322663) (lf 135802505322663)) (lf 1013431976714764496) (lf 3318163)) (node (node (lf 1279072875734843412) (lf 14966718520) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 869299194305052832) (lf 936842191719497770) (lf 869299194305052832) (lf 869299194305052832)) (lf 7449960523) (lf 1245208)) (node (node (lf 97318121824421) (lf 87970057977864) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644899552838074382) (lf 8707709969688055742500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507057660081) (lf 113261241024556))) (node (node (node (lf 900812293645844612) (lf 139651399532616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 100617462112403) (lf 8707718963693170966540) (lf 100617462112403) (lf 100617462112403)) (node (lf 1007709) (lf 13959299128) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 954846693886673028) (lf 14161182740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548349) (lf 1044931880506163220) (lf 1548349) (lf 1548349)) (lf 7315726437) (lf 3195245)) (node (node (lf 106113677910169) (lf 122608297689144) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 846774597218435122) (lf 5302198343) (lf 5302198343)) (lf 13429788191944845590572) (lf 94568603549726)) (node (node (lf 11544125578) (lf 7231979435594699227144) (lf 11544125578) (lf 11544125578)) (node (lf 6510223433) (lf 104464745218086) (lf 6510223433) (lf 6510223433)) (lf 13724936101521842143284) (lf 123157382692916)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 765699906978791436) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762089264516544363790356) (lf 8707718980185845383210) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 253967) (lf 1004396184519131144) (lf 253967) (lf 253967)) (node (lf 64325524332597) (lf 846773496498847758) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321749) (lf 129755123646526) (lf 6510321749) (lf 6510321749)) (lf 3162419)) (node (node (lf 31337759285257) (lf 122607359000612) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 130851816718356) (lf 4362592311) (lf 4362592311)) (lf 16040927463) (lf 3359103)) (node (node (lf 125906229502117) (lf 1071984269629177960) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 13154648132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960527) (lf 131951999451166))) (node (node (node (lf 11074117765) (lf 138552290541646) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 90169349013516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827033) (lf 882808892869345340) (lf 1827033) (lf 1827033)) (lf 14093884494345342271550)) (node (node (lf 149534520999944) (lf 116010289037324) (lf 149534520999944) (lf 149534520999944)) (node (lf 1499191) (lf 738678309751390228) (lf 1499191) (lf 1499191)) (lf 1843423) (lf 3293509)) (node (node (lf 972865490711134344) (lf 14966636582) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139650796011678) (lf 855775199403425830) (lf 139650796011678) (lf 139650796011678)) (lf 13282160193960348811304) (lf 94568200896536)) (node (node (lf 126456052375686) (lf 639585921662042120) (lf 126456052375686) (lf 126456052375686)) (node (lf 15906414733) (lf 846773497975242788) (lf 15906414733) (lf 15906414733)) (lf 62129856946281) (lf 105564391079976))) (node (node (node (lf 4899020807) (lf 9298059838636526469184) (lf 4899020807) (lf 4899020807)) (node (lf 106114751766697) (lf 1071953477733564428) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973385289) (lf 15973351534) (lf 5973385289) (lf 5973385289)) (lf 3375377)) (node (node (lf 5704458261) (lf 116010289053710) (lf 5704458261) (lf 5704458261)) (node (lf 1107986125593821334) (lf 6936714443421567451156) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1013431976446263456) (lf 3473761)) (node (node (lf 10551960965571011592206) (lf 116011631509572) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624206496) (lf 11409817642) (lf 106115624206496) (lf 106115624206496)) (lf 15906726059) (lf 105563317338136)) (node (node (lf 128104984289447) (lf 792724803009429512) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125297862) (lf 114360215797796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1085497268139327664) (lf 139649520484396))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (node (lf 1089971177462849682) (lf 129751768203276) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1007643) (lf 8707718990081450033212) (lf 1007643) (lf 1007643)) (lf 3408159)) (node (node (lf 954862087250813060) (lf 122606687879206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723839311917) (lf 6936777493816350752788) (lf 68723839311917) (lf 68723839311917)) (lf 7852630117) (lf 3457393)) (node (node (lf 105563922088088) (lf 130856849883192) (lf 105563922088088) (lf 105563922088088)) (node (lf 13490512007) (lf 103364830920760) (lf 13490512007) (lf 13490512007)) (lf 15906726061) (lf 98966650126366)) (node (node (lf 15704875146) (lf 114358336749576) (lf 15704875146) (lf 15704875146)) (node (lf 15101206735) (lf 855780697632653354) (lf 15101206735) (lf 15101206735)) (lf 8523800631) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 1572928) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884139) (lf 846764700271607820) (lf 130304812884139) (lf 130304812884139)) (node (lf 990910679573217428) (lf 127554758180906) (lf 990910679573217428) (lf 990910679573217428)) (lf 114852565098911132447113276)) (node (node (lf 113810124955787) (lf 122604673761288) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661720085) (lf 96766553653262) (lf 33538661720085) (lf 33538661720085)) (node (lf 761941) (lf 13154287684) (lf 761941) (lf 761941)) (lf 3178813)) (node (node (lf 10330573028832560988168) (lf 1071979317867429924) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523358271) (lf 96768030408740) (lf 8523358271) (lf 8523358271)) (lf 16040911047) (lf 3506559)) (node (node (lf 1026919682362613892) (lf 15973736558) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695947) (lf 127554087190632) (lf 1695947) (lf 1695947)) (lf 140203907735783) (lf 98967321215016))) (node (node (node (lf 13221798021) (lf 1835104) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 6936741460621285212172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728711) (lf 1071960077219250236) (lf 1728711) (lf 1728711)) (lf 1148555360443678942)) (node (node (lf 149538950184968) (lf 950363984375562252) (lf 149538950184968) (lf 149538950184968)) (node (lf 34638307680295) (lf 801728704534691860) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 3440975)) (node (node (lf 221203) (lf 1004407181917274154) (lf 221203) (lf 221203)) (node (lf 1441187619047702584) (lf 91270203473958) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 128108474212521) (lf 8855247886883911794712)) (node (node (lf 57727112241189) (lf 747685508200841224) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963874826322060) (lf 6936777502612443775012) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1657386792662171728) (lf 116559507521576))) (node (node (node (lf 79791760605869319544422404) (lf 9371873836529263165504) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105564995944616) (lf 9395699724) (lf 105564995944616) (lf 105564995944616)) (node (lf 5973286937) (lf 846774594265645106) (lf 5973286937) (lf 5973286937)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 1044957718626762766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 6567806583544469602324) (lf 35737953558553) (lf 35737953558553)) (lf 1892581) (lf 3162467)) (node (node (lf 88521357615247) (lf 127558315540584) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940565910847266820) (lf 104465417109566) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16846250155) (lf 9298086838244058185752)) (node (node (lf 128104984289417) (lf 96766150508552) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 93469628776486) (lf 1712209) (lf 1712209)) (lf 16846315699) (lf 116559775957036))) (node (node (node (lf 13624254603) (lf 131955623329876) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 8707529813608332689422) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810635) (lf 8707800054874742849596) (lf 1810635) (lf 1810635)) (lf 3522847)) (node (node (lf 2080563219) (lf 116010423418930) (lf 2080563219) (lf 2080563219)) (node (lf 8389107757) (lf 846758097833099284) (lf 8389107757) (lf 8389107757)) (lf 6778560549) (lf 3277173)) (node (node (lf 1351717) (lf 1062972120223285308) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 10738368568) (lf 1646665) (lf 1646665)) (lf 16980517101) (lf 123155906297886)) (node (node (lf 59926403964965) (lf 9127755784) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 96768432701482) (lf 132506252353743) (lf 132506252353743)) (lf 17114783927) (lf 116560312827956))))) (node (node (node (node (node (lf 155655) (lf 131953610063926) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 792714907673067532) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670280) (lf 93466273447978) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8523833451)) (node (node (lf 7453250302387237781643) (lf 139654083887216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 87970460631054) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826971) (lf 12617416764) (lf 1826971) (lf 1826971)) (lf 3326245)) (node (node (lf 12282175639) (lf 129757338665068) (lf 12282175639) (lf 12282175639)) (node (lf 139100905971885) (lf 846758101591228436) (lf 139100905971885) (lf 139100905971885)) (lf 15906676901) (lf 3219847)) (node (node (lf 10773348927599370608644) (lf 1044957721847988286) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 99135164195684672269221896) (lf 1044938478381236284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16980484269) (lf 9371810767442782191646))) (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 1071944681640542220) (lf 103915728511117) (lf 103915728511117)) (node (lf 729111) (lf 11946819634) (lf 729111) (lf 729111)) (lf 139104999932092)) (node (node (lf 113260302033034) (lf 1062972116733624328) (lf 113260302033034) (lf 113260302033034)) (node (lf 103915996995733) (lf 8560136005003482988558) (lf 103915996995733) (lf 103915996995733)) (lf 1810645) (lf 3506497)) (node (node (lf 119307817394325) (lf 122607359016998) (lf 119307817394325) (lf 119307817394325)) (node (lf 8523341855) (lf 90170691846180) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 8264852997332330070040)) (node (node (lf 100616656707719) (lf 6936606350433440595976) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463941) (lf 792727003911766052) (lf 15906463941) (lf 15906463941)) (lf 9372026984762366017742) (lf 123156577386536))) (node (node (node (lf 9597689991) (lf 139654083887216) (lf 9597689991) (lf 9597689991)) (node (lf 7449600043) (lf 801737500090843148) (lf 7449600043) (lf 7449600043)) (node (lf 1826967) (lf 1062957276011003972) (lf 1826967) (lf 1826967)) (lf 3162371)) (node (node (lf 10403094675) (lf 14161117196) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322675) (lf 1062937482922655764) (lf 135802505322675) (lf 135802505322675)) (lf 1585320401457315920) (lf 3539285)) (node (node (lf 4093812749) (lf 14966669354) (lf 4093812749) (lf 4093812749)) (node (lf 106115691421857) (lf 846770199171924010) (lf 106115691421857) (lf 106115691421857)) (lf 1080992018976014504) (lf 105563317338136)) (node (node (lf 57728185999397) (lf 846764700003172360) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 11006312484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192074417) (lf 100067101294636))) (node (node (node (lf 110512261243017) (lf 113263120072776) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378131176279400466) (lf 8707709956493916209164) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 15101272217) (lf 103361878130744) (lf 15101272217) (lf 15101272217)) (lf 3375389)) (node (node (lf 117110136316053) (lf 122607358869524) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 801737500627714068) (lf 35737953443865) (lf 35737953443865)) (lf 1990891) (lf 3309929)) (node (node (lf 8191210140627843104910) (lf 1728688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369674949) (lf 11812470900) (lf 15369674949) (lf 15369674949)) (lf 68727060930605) (lf 138548666662936)) (node (node (lf 1044931881915941000) (lf 7674692286165279014920) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223439) (lf 11812519974) (lf 6510223439) (lf 6510223439)) (lf 64328208916533) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (node (lf 103915728511147) (lf 81373255860236) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 7674692304856976687146) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 368653) (lf 1004380791356112904) (lf 368653) (lf 368653)) (node (lf 64324987412501) (lf 6936741461720796839950) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 8560226103384309628990) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 12282224791) (lf 1004393987374891044) (lf 12282224791) (lf 12282224791)) (node (lf 138551150149804) (lf 127553281785876) (lf 138551150149804) (lf 138551150149804)) (lf 7449944167) (lf 3441021)) (node (node (lf 99517145063557) (lf 14161576004) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 1062953976402378814) (lf 128106595131529) (lf 128106595131529)) (lf 8523751535) (lf 9298086841542593069086))) (node (node (node (lf 11074084997) (lf 123159127523406) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 792723703766220812) (lf 130304812884133) (lf 130304812884133)) (node (lf 974871) (lf 11812110392) (lf 974871) (lf 974871)) (lf 14093884496544902529118)) (node (node (lf 5435940877) (lf 950350790235832332) (lf 5435940877) (lf 5435940877)) (node (lf 103366241173668) (lf 8707908115977032499214) (lf 103366241173668) (lf 103366241173668)) (lf 778319) (lf 3195205)) (node (node (lf 7969714099905612644488) (lf 1044957720237375526) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 801732003874881574) (lf 140200551833759) (lf 140200551833759)) (lf 13282160193960349040680) (lf 7084306412609045069848)) (node (node (lf 126456052383911) (lf 792711608869699592) (lf 126456052383911) (lf 126456052383911)) (node (lf 14832771213) (lf 93469494558756) (lf 14832771213) (lf 14832771213)) (lf 1144046262788341966) (lf 139649252048936))) (node (node (node (lf 13356032135) (lf 8265042170506912530496) (lf 13356032135) (lf 13356032135)) (node (lf 7449403407) (lf 936845488912203788) (lf 7449403407) (lf 7449403407)) (node (lf 9076798002143725928598) (lf 1071986465498316908) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3547567)) (node (node (lf 1220629) (lf 1004392886386851854) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 792723704303091732) (lf 855784546461073558) (lf 855784546461073558)) (lf 8302034753247350751392) (lf 3375457)) (node (node (lf 1279072875734843404) (lf 116011094638652) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 106115624304816) (lf 1044928582776586282) (lf 106115624304816) (lf 106115624304816)) (lf 16040960235) (lf 138548666662936)) (node (node (lf 92919941079177) (lf 10738532360) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 846766897684250660) (lf 114912858267791) (lf 114912858267791)) (lf 132506789224625) (lf 123156845821996))) (node (node (node (lf 900812294652502150) (lf 9372081006510169096264) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133602945179827) (lf 104463000387596) (lf 133602945179827) (lf 133602945179827)) (node (lf 761883) (lf 129750157590584) (lf 761883) (lf 761883)) (lf 3490077)) (node (node (lf 954862087250813074) (lf 116009483894820) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362575925) (lf 1062946279015677972) (lf 4362575925) (lf 4362575925)) (lf 7852597349) (lf 3244397)) (node (node (lf 123705863954585) (lf 127558314950712) (lf 123705863954585) (lf 123705863954585)) (node (lf 6912860231) (lf 936846589766008882) (lf 6912860231) (lf 6912860231)) (lf 139104396091627) (lf 94568603549726)) (node (node (lf 15704883371) (lf 8560145008904202862600) (lf 15704883371) (lf 15704883371)) (node (lf 7583965257) (lf 129753513033766) (lf 7583965257) (lf 7583965257)) (lf 2023543) (lf 1474612)))) (node (node (node (node (lf 80273610948740) (lf 138550679928886) (lf 80273610948740) (lf 80273610948740)) (node (lf 95119232770189) (lf 96767761809420) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 104465013653546) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329366077)) (node (node (lf 5301854223) (lf 116010289004552) (lf 5301854223) (lf 5301854223)) (node (lf 31339638464533) (lf 882802293517877262) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 130854635290686) (lf 8389402717) (lf 8389402717)) (lf 3359031)) (node (node (lf 10330428896601853558792) (lf 122606552809508) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356211743) (lf 9933062164) (lf 35738356211743) (lf 35738356211743)) (lf 16577798375) (lf 3383707)) (node (node (lf 810742502202318980) (lf 1071986468652433516) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8560262138234951729288) (lf 1044949473497514064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523735143) (lf 138549069316126))) (node (node (node (lf 13221601413) (lf 139651802185806) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 792724803277864972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777863) (lf 936852088397889596) (lf 1777863) (lf 1777863)) (lf 115457101795695841518534718)) (node (node (lf 1225023080049508360) (lf 122607358803980) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 34638441930803) (lf 747685509006147604) (lf 34638441930803) (lf 34638441930803)) (lf 1827023) (lf 3342661)) (node (node (lf 972865490711117960) (lf 122607359049770) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1581121) (lf 936839992696242214) (lf 1581121) (lf 1581121)) (lf 13282160193960214593576) (lf 98966247473176)) (node (node (lf 1384489) (lf 720657313366704136) (lf 1384489) (lf 1384489)) (node (lf 15906611341) (lf 1044931881579905060) (lf 15906611341) (lf 15906611341)) (lf 62129856946257) (lf 9371810772940340330536))) (node (node (node (lf 2751668233) (lf 8855365002464456196160) (lf 2751668233) (lf 2751668233)) (node (lf 132503030833321) (lf 96766419435532) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973385241) (lf 1441908) (lf 5973385241) (lf 5973385241)) (lf 3408145)) (node (node (lf 46732801155093) (lf 122607358820366) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 738671710534139924) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 843877) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 122608701276228) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115489988768) (lf 97868347342898) (lf 106115489988768) (lf 106115489988768)) (lf 16846282987) (lf 9298023787849274884120)) (node (node (lf 97318121808009) (lf 6936741458422261956616) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 129753378816036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1990771) (lf 8855337969871575646252))) (node (node (node (lf 9597722763) (lf 139651802185806) (lf 9597722763) (lf 9597722763)) (node (lf 133052988022930) (lf 9396191244) (lf 133052988022930) (lf 133052988022930)) (node (lf 104576584825608356753915930) (lf 104466221613116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927)) (node (node (lf 2080579607) (lf 122606956314666) (lf 2080579607) (lf 2080579607)) (node (lf 8389140541) (lf 8707664924895688933396) (lf 8389140541) (lf 8389140541)) (lf 7315693637) (lf 3482023)) (node (node (lf 123156108132504) (lf 1728568) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503843527) (lf 104464342564920) (lf 15503843527) (lf 15503843527)) (lf 139104396091621) (lf 100066161770526)) (node (node (lf 1417261) (lf 8707908112678497615880) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 882802295396925482) (lf 16174948559) (lf 16174948559)) (lf 17114783987) (lf 8265042163909842763828)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 855771899526365196) (lf 130303739125901) (lf 130303739125901)) (node (lf 972894631594852500) (lf 129753781469226) (lf 972894631594852500) (lf 972894631594852500)) (lf 139105067180221)) (node (node (lf 113810124955783) (lf 950362884595482632) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325524299813) (lf 11812323342) (lf 64325524299813) (lf 64325524299813)) (node (lf 1024093) (lf 129757942218856) (lf 1024093) (lf 1024093)) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 14161313828) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956063) (lf 801730904363253796) (lf 69823350956063) (lf 69823350956063)) (lf 16040911015) (lf 3539327)) (node (node (lf 1026919682631049348) (lf 1728628) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1925323) (lf 15570567272) (lf 1925323) (lf 1925323)) (lf 132507192058063) (lf 100066832859176))) (node (node (node (lf 1006706695) (lf 138553498501216) (lf 1006706695) (lf 1006706695)) (node (lf 4228210727) (lf 7010528436916257636364) (lf 4228210727) (lf 4228210727)) (node (lf 2023635) (lf 103365905121340) (lf 2023635) (lf 2023635)) (lf 1148555360443547838)) (node (node (lf 1204243) (lf 1004407179904008204) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 87970862792724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12986944728738600517712) (lf 3457359)) (node (node (lf 10671579283) (lf 1044957720505810986) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028284) (lf 11141382182) (lf 175926223028284) (lf 175926223028284)) (lf 132506789159081) (lf 98966247473176)) (node (node (lf 31338833174537) (lf 765699906710355976) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298791052) (lf 801730901410463780) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1657386792662138960) (lf 138549740404776))) (node (node (node (lf 92919001325703) (lf 116561118134336) (lf 92919001325703) (lf 92919001325703)) (node (lf 131953275011240) (lf 7010609501709550452748) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272277) (lf 103366038880306) (lf 15101272277) (lf 15101272277)) (lf 3375385)) (node (node (lf 99516071190675) (lf 1071979316391034894) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772715033) (lf 765693304271880212) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 3260771)) (node (node (lf 88521357582479) (lf 129756533489772) (lf 88521357582479) (lf 88521357582479)) (node (lf 1459221260487139332) (lf 114361021759568) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 15772246187) (lf 116558433779736)) (node (node (lf 792726454291169416) (lf 846773496096194568) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750412361) (lf 96768163774502) (lf 53331750412361) (lf 53331750412361)) (lf 1126035163082014898) (lf 8855446056262632734764))) (node (node (node (lf 10403045515) (lf 138552693194836) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579237) (lf 81373390077966) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056413) (lf 114361826410556) (lf 2056413) (lf 2056413)) (lf 3178789)) (node (node (lf 2080563207) (lf 14161281080) (lf 2080563207) (lf 2080563207)) (node (lf 11658900736126696718380) (lf 1062930883168108564) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 15906709733) (lf 3309941)) (node (node (lf 29140078370853) (lf 1071979319478042684) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 1310776) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091565) (lf 1294366)) (node (node (lf 33538124898317) (lf 720654015100207116) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206729) (lf 11812552746) (lf 15101206729) (lf 15101206729)) (lf 16577781943) (lf 131953475846196))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1490998) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 6567707499954620760076) (lf 59926403915789) (lf 59926403915789)) (node (lf 696403) (lf 11408965674) (lf 696403) (lf 696403)) (lf 17114833147)) (node (node (lf 1155085) (lf 9372081028500401651824) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 10738581518) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728715) (lf 7674728344649111994430) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 10671546515) (lf 130856850292846) (lf 10671546515) (lf 10671546515)) (node (lf 105565801316524) (lf 103364025614356) (lf 105565801316524) (lf 105565801316524)) (lf 15369543845) (lf 3375485)) (node (node (lf 99517413531813) (lf 14161526846) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 1062952876890751036) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007368016167084) (lf 109961766567966))) (node (node (node (lf 4630814725) (lf 1638472) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 87970326413324) (lf 130304812916909) (lf 130304812916909)) (node (lf 778263) (lf 104465416306744) (lf 778263) (lf 778263)) (lf 1139548160517701820)) (node (node (lf 113260302033030) (lf 1071979315988381704) (lf 113260302033030) (lf 113260302033030)) (node (lf 99517816152213) (lf 103363622961166) (lf 99517816152213) (lf 99517816152213)) (lf 16980353237) (lf 3522881)) (node (node (lf 119307280490633) (lf 122606687027238) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691372703) (lf 11007164452) (lf 106115691372703) (lf 106115691372703)) (lf 62129454243913) (lf 86871619387416)) (node (node (lf 127005875314855) (lf 76974940848136) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906463885) (lf 6936741473815424745508) (lf 15906463885) (lf 15906463885)) (lf 1144046262788374758) (lf 131952670539816))) (node (node (node (lf 11208302727) (lf 2064508) (lf 11208302727) (lf 11208302727)) (node (lf 7449436175) (lf 96766418944012) (lf 7449436175) (lf 7449436175)) (node (lf 2023623) (lf 13154779204) (lf 2023623) (lf 2023623)) (lf 3285391)) (node (node (lf 12013707411) (lf 14966423564) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1071944682177413140) (lf 100617327796375) (lf 100617327796375)) (lf 123709890896033) (lf 3359063)) (node (node (lf 1279055281267048460) (lf 116010423550002) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 106115691323553) (lf 855777398426681386) (lf 106115691323553) (lf 106115691323553)) (lf 7449976939) (lf 109961363914776)) (node (node (lf 57727112224777) (lf 936836692550746120) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 7231970443788607258660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507191877809) (lf 105564659515436))) (node (node (node (lf 756688309476966532) (lf 131954818023496) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11289920813158069854226) (lf 8781496932788888633356) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14564270233) (lf 12616958008) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 117110136283269) (lf 950362885400789012) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511056563710617616424) (lf 96766955814932) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 133056612319460) (lf 3342697)) (node (node (lf 8191210140627843072142) (lf 1826992) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14295801989) (lf 1441952) (lf 14295801989) (lf 14295801989)) (lf 110016824881924623630630956) (lf 139648178307096)) (node (node (lf 1400875) (lf 8560136001704948105224) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 7010609516003201613862) (lf 7583965263) (lf 7583965263)) (lf 13724936101522781798452) (lf 105565196386356)))) (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 738678309214519308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 8707709972986590625834) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 94567463469188) (lf 116009215262728) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538930286629) (lf 8560054940210190172174) (lf 33538930286629) (lf 33538930286629)) (node (lf 2056347) (lf 114361960628286) (lf 2056347) (lf 2056347)) (lf 3162411)) (node (node (lf 12282159239) (lf 1004396186398179364) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898681516) (lf 1062930883705405460) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7047274535) (lf 3473789)) (node (node (lf 125906229469349) (lf 1062977069569114216) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 1071961175657136190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211023) (lf 116558836432926))) (node (node (node (lf 13221568645) (lf 131955220676686) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 6936714439023520940044) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038938879508502) (lf 1441848) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884496544902398014)) (node (node (lf 5435940873) (lf 1004393985764278284) (lf 5435940873) (lf 5435940873)) (node (lf 103366241173652) (lf 129751902421006) (lf 103366241173652) (lf 103366241173652)) (lf 1040479) (lf 3227973)) (node (node (lf 972865490711134356) (lf 1062965521677123622) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139650863194294) (lf 91270202982438) (lf 139650863194294) (lf 139650863194294)) (lf 108807456308923179341512744) (lf 92369177608216)) (node (node (lf 126455112851590) (lf 7231763262812585050120) (lf 126455112851590) (lf 126455112851590)) (node (lf 15906513037) (lf 801737501701455908) (lf 15906513037) (lf 15906513037)) (lf 1144045712696983758) (lf 7379562412976084877352))) (node (node (node (lf 7305658333200028598407) (lf 8855337980866691924032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600015) (lf 1044931879969292300) (lf 7449600015) (lf 7449600015)) (node (lf 1777753) (lf 129754184188012) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 5704425491) (lf 1004393985898496014) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974220161190) (lf 6567779561946705330196) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1013431976714764448) (lf 3408225)) (node (node (lf 1279072875734794252) (lf 122608164405308) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 106115624304800) (lf 1062942981286101034) (lf 106115624304800) (lf 106115624304800)) (lf 16846266603) (lf 139648178307096)) (node (node (lf 128104447402149) (lf 792723703497785352) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 103365099356196) (lf 131405666967695) (lf 131405666967695)) (lf 1085498367919587536) (lf 1409068))) (node (node (node (lf 900812294652502148) (lf 131955220676686) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 100067639189650) (lf 107761535320076) (lf 100067639189650) (lf 100067639189650)) (node (lf 1007691) (lf 15838576696) (lf 1007691) (lf 1007691)) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 122606553661476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311925) (lf 96766956306452) (lf 68723839311925) (lf 68723839311925)) (lf 7047258181) (lf 3342701)) (node (node (lf 123708011454623) (lf 129756532932664) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 1044932980823097394) (lf 13893181639) (lf 13893181639)) (lf 16175177963) (lf 9371720695450234617886)) (node (node (lf 128654404575370) (lf 104462731952136) (lf 128654404575370) (lf 128654404575370)) (node (lf 7584096337) (lf 96768432209962) (lf 7584096337) (lf 7584096337)) (lf 8523800691) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 801728703997820940) (lf 130303739125925) (lf 130303739125925)) (node (lf 990910679573217476) (lf 107763548586026) (lf 990910679573217476) (lf 990910679573217476)) (lf 14020088513050675216444)) (node (node (lf 647183) (lf 122607358771208) (lf 647183) (lf 647183)) (node (lf 64325255864357) (lf 936845489046421518) (lf 64325255864357) (lf 64325255864357)) (node (lf 794717) (lf 129755526299716) (lf 794717) (lf 794717)) (lf 3178809)) (node (node (lf 10330573011789929414664) (lf 1004407181514620964) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 747687708834709540) (lf 69823350956087) (lf 69823350956087)) (lf 15638257863) (lf 3408255)) (node (node (lf 1026919682631073957) (lf 15839420524) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8560262142083443769480) (lf 114359947657296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523735119) (lf 139648580960286))) (node (node (node (lf 11074183301) (lf 1736788) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 91268860657676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023641) (lf 1044938479454978108) (lf 2023641) (lf 2023641)) (lf 140204578889919)) (node (node (lf 149538950201356) (lf 950357387305697292) (lf 149538950201356) (lf 149538950201356)) (node (lf 31339772796967) (lf 765699907515662356) (lf 31339772796967) (lf 31339772796967)) (lf 2089183) (lf 3424585)) (node (node (lf 1269787) (lf 122606955462698) (lf 1269787) (lf 1269787)) (node (lf 35738356260921) (lf 1044926383753330726) (lf 35738356260921) (lf 35738356260921)) (lf 128108608430249) (lf 7379508360984463310872)) (node (node (lf 31338833174565) (lf 81372987424776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298791108) (lf 1062946280089419812) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 62129856913489) (lf 109962437656616))) (node (node (node (lf 4899151881) (lf 113262583201856) (lf 4899151881) (lf 4899151881)) (node (lf 132504104607917) (lf 11812306956) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288969) (lf 1062947375842525234) (lf 6510288969) (lf 6510288969)) (lf 3457297)) (node (node (lf 5704425477) (lf 122605076414478) (lf 5704425477) (lf 5704425477)) (node (lf 35737953558581) (lf 90169885884436) (lf 35737953558581) (lf 35737953558581)) (lf 942183) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 116012436815952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 11812470840) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 109961363914776)) (node (node (lf 128104984289445) (lf 8560054936911655288840) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297806) (lf 11006804004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679219) (lf 109962706092076))) (node (node (node (lf 10403029131) (lf 9372081009808703979598) (lf 10403029131) (lf 10403029131)) (node (lf 133053122240658) (lf 720657313769357326) (lf 133053122240658) (lf 133053122240658)) (node (lf 1827037) (lf 8707746011679214305340) (lf 1827037) (lf 1827037)) (lf 3473695)) (node (node (lf 1677910023) (lf 14161412256) (lf 1677910023) (lf 1677910023)) (node (lf 4094074925) (lf 801722105317441556) (lf 4094074925) (lf 4094074925)) (lf 7315693605) (lf 3178869)) (node (node (lf 123158188531870) (lf 950367286131720252) (lf 123158188531870) (lf 123158188531870)) (node (lf 13893165191) (lf 114359947362360) (lf 13893165191) (lf 13893165191)) (lf 16175177957) (lf 100066161770526)) (node (node (lf 33538124898341) (lf 129751499767816) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573321) (lf 1044931881982558250) (lf 123709085573321) (lf 123709085573321)) (lf 16577880247) (lf 109963242962996)))) (node (node (node (node (lf 4630585349) (lf 139650862661696) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 882793497290637324) (lf 103915728511141) (lf 103915728511141)) (node (lf 990909030104334484) (lf 11409457194) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104127525053)) (node (node (lf 86871016292486) (lf 1004407179635572744) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325524299797) (lf 1062927584633225230) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101305045) (lf 15570206824) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 88520954929301) (lf 14966620196) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228309023) (lf 90170691354660) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 6641539518842936737816)) (node (node (lf 1368103) (lf 1826932) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 15839002732) (lf 1663115) (lf 1663115)) (lf 140203907735759) (lf 100066832859176))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (node (lf 2886000655) (lf 7231889365801174908940) (lf 2886000655) (lf 2886000655)) (node (lf 1728663) (lf 12617908284) (lf 1728663) (lf 1728663)) (lf 1148555359906676926)) (node (node (lf 3422724115) (lf 1044957718492545036) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 846764700808478740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 10671579275) (lf 1062972119015325738) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 96768433061930) (lf 175926223028280) (lf 175926223028280)) (lf 1080992019110461640) (lf 100065759117336)) (node (node (lf 57728185999399) (lf 96767761776648) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970471896088716) (lf 97867541135396) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1657386792527921232) (lf 6715425585324827770924))) (node (node (node (lf 110511187370119) (lf 8855446067257749012544) (lf 110511187370119) (lf 110511187370119)) (node (lf 131954281685164) (lf 7231970430594467725324) (lf 131954281685164) (lf 131954281685164)) (node (lf 14564368585) (lf 1062947376379822130) (lf 14564368585) (lf 14564368585)) (lf 3408153)) (node (node (lf 117108257235091) (lf 14966439950) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542185) (lf 6936741465019331723284) (lf 35737953542185) (lf 35737953542185)) (lf 1990885) (lf 3342691)) (node (node (lf 105014166282383) (lf 130856045117550) (lf 105014166282383) (lf 105014166282383)) (node (lf 14295834821) (lf 127555161292904) (lf 14295834821) (lf 14295834821)) (lf 9224444023324234301610) (lf 8855446045267516456984)) (node (node (lf 1044931881915957412) (lf 936845488643768328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843434569) (lf 846773498109460518) (lf 62127843434569) (lf 62127843434569)) (lf 68727329415253) (lf 139649520484396))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 738678309348737038) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810587) (lf 127555966140476) (lf 1810587) (lf 1810587)) (lf 3227941)) (node (node (lf 3691241495) (lf 14966587448) (lf 3691241495) (lf 3691241495)) (node (lf 106115557138605) (lf 81371645542420) (lf 106115557138605) (lf 106115557138605)) (lf 15638241477) (lf 3252619)) (node (node (lf 10773132750418941878276) (lf 116011094147132) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 44535120437257) (lf 855787294031331388) (lf 44535120437257) (lf 44535120437257)) (lf 16175177901) (lf 138549069316126)) (node (node (lf 59927477723179) (lf 792711609138135052) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174948553) (lf 801734195918815274) (lf 16174948553) (lf 16174948553)) (lf 1144050111280365750) (lf 138550545711156))))))
set_option maxRecDepth 524288 in
private def p21352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ea6f4c035011d379e36c86a706811bce37a86f29bcb12a42bd86209bc712a43104dc586360cfa6dfc4551b892f8620484a71b7d274e5f081c913a51a4637a86909bc3034c0a54ddf881236fa6a8c4b10126354419e4ddd893a03446db8d9102311c6e257871a9ad712bc6b54ddb894e18a26bcc39b09210b3e25584950c0635e2166c2cd08960b3a6ecc66d0dae1c4238dc71b02a9375e2fd8dca9bab04146e9c461025d372e25b8dca9ba312cc6bfc465099d1b1e389833c88ef11fc23b8d7e8d2b1c5434a442f8e2a1b1c2174dcf8bea17e42734d6f88e635ba20dc4610835100e259840308c6132a353c6a90d4d373638c86bd8dea1af26e5c6070c79372602b811a9b8f129c3124dc581a604626b4c4b1064635a26e1c31f1959370618083549af318bc6bc84c09b7f039420d4dbd895e0c946b344bd88ae0fa425e49078b56241a6ddc6090c4936e62508401099536de06882f902951b7634c84d90de21b726dac057022d36ce28081969b6312e41938db1008a059a6d8c4b9064e360469e813d002935a63018d691959361e22b83eb097d35b624b8d6c8dab1a7c35287150dae19c436a8d8702a936be2c685bc9a4310246904dad9ada03d436c81550cf71aa433d4dab853a2efa6d4c49708b235b408c8da78da2198638086609ad304d46b74d49862e35a46b847139a921c4a6d2c4b70656058c247863c9b470f3c2d44d7b8c1e183427346798cf235ec19e4da18812106a20bc35f082d367e5b18b3f04822caa6cec69f067935463528d5102ad366e27e85869b33102420b4d978dae1b526cac0c704dd364e0a58d918cce197a6c7c13901ea35040aa4cb999720462037c30b171501b6036800900dd363625186249b170b6c19f4d898962024c0ac4d87884a13026c2cc5d179e09f46334d8381a6355e2038d568b3316642cd84e69ab712bc6ad4d8189720c9c6bfc10d02c5356e26086cd0e2a19c43898d5a9abb11542038d5c9afb1b546bdc6d70d4935e63668d778e2a1c4a6bac4a90af6189a6b9c2f51a8535c625785f3062e18ba6b7c4af0be60c8c3174d6d88b213026b5c62f1ad31c4c38a869f0675359e2c6863099870dbc1cb470b9986185a384c70b0e11359638686c10829358e3678cae8d831c043604d61880e114420a8535195d357e25786031a8618bc384870b0e2d357620a81190d7f1afc385865e9ab70554216862e9ab31afc38586729aaf105436087010cd2052a6aac5130c75330e66187089aa704140974d518dae19e26a7ccc50295199e38586669a9b128c2674d4b80a202e2658c31519620cec3388d498e2a1a7a6a3c1051a8b17ec1684d438c06185a6a0c14b1a7f19c438a866499bf12cc66f4d3d827e058a69dc4a506be106269cc07919c134de290851f089934d62ac85a69a6717ec31e4d3189c234be02381ae843b01e404741f18aa601e410e81f09a5b14646844d2b8a3a169a694c0810921339e28e855919ce06ca693c55303d9349628c81d30ddd151621a84370a89348e30386249a43127c20d4d1f80fe07ba359c6cb0d6534761d383b50921346e0638d19806203a268bc50f0a6134562a4856a9a27083c0f84d1186e60052687c41106b5343622f844c9a1715342c34d09809206ca683c4a90c49341619485a69a0713942d346458c8a001a680c5050b0d33fe2ad84908dff1bfc3764cfd8df21c14371469389f210441ae43b1806e0aa40ce43a587620e9424846638e061a4a326c64d0cc518ae26c86e90e061b6a311c62308fa18aa67dc04d089933e6289854099ef1ac437dc6f10df5191e2eb85e98d62191c37d85e899eb00cc11581948ddf01240d7464b8c961bba343c7030d0d066e01d850703351b7e37485688aa3136432586de87a3012c1e8851b06f1153e2a78551092106a627380150352139c00a85fd19e7043c16a4ce9839633cc0cc84db09ba33a2679c009001606bc678c4e103dd33be2a981ee84cb02fc1324ced8d261c0c34b4ceb8076141c1b4468f8e061a3a002c1bf056e0e64002826699d306bc673c00f03dd0f0621c82d487770f0423d83ba99cb1bfc3574ce38076141c0cc467f8dda157637f867e8107157404181f099c315640f74cdf893e11742664cdd8ca6328638a8670814f13fc29f40a5814a003c0534c8f8f2602544374c6b98d631f419b8c8e993f328464f4cdb8e7a015c3fb4ca1994216cc6514cd983c60774280853e99af01fc2a981f28a8b12cc264863b091a0f4a2a1c54509b6150a66ac4b3081211742264cd389660fcc1cd83d499a301e4107808e92ab15642d448bd92aa254c22648bb917622f42264ccf8ab607ba65accb502d2333609f80148733143c0d14393873210d41c9472381261c8a2abc5570aaa1242665c46702611c8e04b87229993119c09945358d9e14ce38586be89ab14d426a8532998f125c0a484bf198b199c661c70b0d9d109e21684270c5d330625a836f07360fc41ea4cbf86de12cc1fb83d4997b12cc1fe84a1099532ee2ed827493a7274c4ed81bf13c116b62ac81f28b5716b427085aa997319c438a865c8e3718bc09ac6790dae1c6a095c135087204aa65bc08103e132d6083813d02d132ce2b8858109cd32c62588139062a32b2657c4ab08a2124c2604cad81fe0552655c4ab07de11642624ca988b212f2653c07700f61242652c0c704e5) (ReplayFast.packedGroup 6 0x80c51c4ed983ee07e45244ed7976628b40fe8ba49dab07dc0fd8c389da730f452a81fd17f51dd676783250ee93b464038ecf863e0c843c04cb981ea32e47014ca980ae32a235dc0570d7521e628b851508991d763ae845910f13b160fb8bfc9b573b147678dab18b93b3e143828b179d3b165eb8ec519093b36282822f0339046607c8118933f266430a899e9d97002c0f74ec981ea1dda763c3fb09a13b161418c609d87094c11d4ec18802134275fc3ef09853ab60688eac9ac719846df40f38cce358a076c0f3001a03b2255c0d309553af628c81b29d77002c0344d5982aa356420a4eb981a20b64255400781120d6434c80069d6f00cc0474eb58c0e341a759c6031ac934062a98d009d630c943e94eaf9c920f22756c2d902313aae03c81ee9d530fd41eb4ea784b20d32752c05901713a8e36c8ea18cb202e274fc3251b113a762cf83d29d37024c05c42cf8be60b3a74ccd7b0c753a5e019819c8a7714dc29d84e69d2b02540a94e93865235ec31e4e91833200240d74e8f8d321a12623cc4708222bc22d1c5a30b42139a746c13f0136058272fc58b0c0635dc72f863101220c440b34e8b86f21132744c0d9160d3a1e2f180d905f22c12732ce6502a53a1604981569d0739d466284c09d03365c2604e7f820601aa73ec075011d39ee08281329cf30dbc1e94e7799661c043104e2b8d9e199c3848e2a9ceb04e40a5456d8aea15b2739c44b025d39c61b48503077939be72a86288dbf136436f4e6d8dc214b2315c62b0ad539ae21a8449026139a61b58e249ccf112c0994e6588560f12731c58b1cc30f241e3842b08e2054a72fcd770d72180c2c5862d08520f226b9c45d1ae5077e02381de9cbb0cb40b14e5b8786373431646bb81ea025408b86610d75396622581629caf126406a85e30829395624683be9ca717ec19686429ca3024c0a94e4f808a01a2726c0691c9700440744e498d7a19da723c6030c59391601780290775390e1db803506d137a61db80751bd1390625184ca9c7f00c404745dd8bee09b42ee4d6f88de18b2656cca11aee35bc65646b58ad21ad43714e3d805601a271dc01301d1032e08480ca996b01fc67046bb8cea1aec65a4e3986ae0eea71bcd6100d1331e0878cc69c6b0c946d64e3381ea04e40a94e31892e130409c8e2f8d9a32840a94e2d8c0618ba715cded0c2d032e13580ca9c530e6c1e94e2789461342712c58f079114d625f85350829388e28e81b28aaf155c2d44e21862205a270fc58d0c6538762fd863c99e706946794e0d893e11742654db78076141c0ce4db18c0e18ea6d4c2a7039e0b4a6d3c6670dd5363e24b8e1c9b0f163419086328d2f191434b4d838942132a6b9c49f099d3586015802f0831331e0848014996b12b46d34705821a36c2255c4ab1b5112c62588d8e8e07126c6c146d589561b52323c2810c8d1be625c8cb48deb12ac66346f189263582375c49d1b6d1b9e14f8e0c8db712ac6c346d7893a35ca365c4f506b9055e2588156898b12ac26243c5895a0f1220ac4070829130e25584c28c5f12bc31741538962054a0acc4b102b118c625786308c5b12bc3164635895e18d21e5c4ad07950f2625683c8878712b41e143c7895a0f1a336c6d70cd91b2638286f88d5b1c1435646b58e0a1baa32bc6f50cad1a7634e86e68d331a7435a464f8d96193a32dc6f10d311926378865a89b31c0c26c46458e06191226cc6db09b111d63648474800f192400344bd895612f20aac4b102a9387622c84bf895612fa20bc45f094a105a70dc10102c518ce25786329aab12dc6aa4d3d897234f26a6c4b71a991a4e01286928bbb102c2ee40cb881a032a268c4b309a1133e25984ce899b12cc26644cb8966132a20fc409083d10662048418883b102420e43d5896a0f52269c4b309a50f5e25a83d687a712d41e943d9896a0f62321c4b70c8518ee25b863a8c7f12dc31f41678972059a0b0c4b902c1058e25c816282cb12e40b2463d896e18f2320c4b70c811bfe23186fe9c330ca46eb4ce9841633a265ec463197905a625c816886e30dc42264da782a611c41e24ca988b212ac08d8da71951385e1cd83bc9c2b00a40334e13865a11da708c4e30a8135562fc8d549c1f181c699456d8ada373a167c321059d383614c82a11781382e08682d09b8710444b14d658bc6359237fc4b309420ff426646af8ad21bfc3574d578bc6355a6b4c1391ad13596203849d05f235926dcc4b31b7135b608281309acb185c06c8d648e2b12ac6b646718e2a19c46e14d57893a0be46ab44c189561302704c1391b85364e6c981149c0f0e6c25083f3076d38160728dd49c0712c407a81549bcb1c4c19f47018c16182427346b78e021ada354c6071bc919be354866e9c03015408a4dff896635326fec57b0c45359e2578d669ab7356c21284230e3537ee0d08b2a97c311845f04d3389720cb46994413880e104a6aec0d31ab92bae33386a0949f2bac5278145186d37e635c86529aaf03646ab4df781b2052a6f9c2ad1be60aba6d6c497027212c46d6441b8812129c20d4df5819a052a656c4b1064632b26f9c0370331370e2588dc29be3199c32a46598d521962025c04b01451ae638a86b8823b00a40474115823a109408a4def894635fe259816d1afd37b6239846b029537ae33086a2882f102420b4d3b8812)) (q (ReplayFast.packedGroup 6 0x12dc18c809910b51b5605486d512a2090c49a46d581521b5478c8925049225423d1c7a3125502a60548f1e912322440e481c31231224645081c51121225e015806a815302a403888df11ca225c489834711dd23964a5834711fd225e03881b70386225c1a388f305820ab244bc1b51e222494219889691bf23941a388ff11de06d40e281b70386237a472c1b51e22244c4a58525036e070c3d1892491bf23cc3d1c1ad0356146402388a08f43011c0d540a98152088c4b34433808e086628c81ae8153267c4c1407180e212d425c87a31e4901c621980710432021c0c38253046202a446f894f0f4202ac44b47a1828a23e447281230f4102a603f80a8920b12dc78d87ad864a1eb2463c8bb11a2093c4a048bb848a090c46e41a988861114168826b04da06a2054c4b5097202a478b81dc8f4312cc25c81748dab25847968950886710cc48544418bae179a113cf31131105fe3018d5a80e33cac03882ff044e23340bf820d121e12dc25c83310486245a0bfc17f044f0bfc175818705463c7425c8769088a110c113831105a23c82113c139092e1e840f4c6d5067905fe489807184320bfc13c822700e21104106843311e901c60fa817f0cfa1a3c2a4807103d122d60e888b1808e14740d7422785fe089c4828433896612e40bb422785fe12cc25c82270865110625984b9086705dc47c4219918e0bfc2208443096e111425c8433043222ec10c88c7116a083445882431e5622a210cc8c705fe12d425c8225043224d478f8951048608f446a890712493cce2d5899a9e6312dc25c831b06321e0245dc33111753cbe01f81a2915f3c644574f2b896a12e40524ec38a1a14ba483c0490141231e4b38907041e231a483c9671d86262425a84b709723c7c12b8347014a241c4a2824711bd3c7e25b84b906613b0e78f8f2b1e5e084410784b71e623ccc3d683191d86207a799c3251e6312dc25c87810ed20c6c76187789e5f3cac79788b49e4312dc25c87691e421eb2797c0790b5a2584796c24b124a02a412788d49e5725141218f269e5312d425b85c30b553c9e25a84b91e4b029446f4775896e12e43ba45738ae6139a050c07501413c6625a84b70ab23c62791c4b5096e156428985ae9e430c8c3ce4f1f918e061c3d18221096a12e405288d49e3b12cc3d24f1b89721da23d1c4b509721da404a87a29e3314742d7468d8d3a1a3278bc04501413c5628e86ee82ff00840bf40a9896a12e403f804901513c46788894a9e270a4414a8bcc9e23256c0e289129e1f0c943b54f0d803a0602785c04d00920f5268fc5530422347a783c4f71dce368e33f85688b83153428e85c11b453b9e010818098e71a643284c378b2e18c2607c46502e204ba5fbc45710cd2ebe14a827f175d2f2e5658b27052a2df25dac4a71b3116762ce837507a50e361c684ff005e0da203ec0c500fa0052262c45709892eae5248bb3040e30e2532cee703d9204e16c8812948330fc5dc820314ad28ee61b8bb503ee2fda37ac6f5175a290c1018c108deb1bd40fe81f714651bd637a8bce945f0ac40638276889729042258a3b03f628ba225c201089529065328bcb03f2303a518ca3103fa080c5d54a31948207dc5184a6b8016004c0754a5d801200440754a3d94ba28f460981fd14d528f60ff8209147929766398c09040229726c9c141092134262828198800300040f44c2784a60d3229ac4510a69309632c86d8974f05ac0b14a9187e6132a37aca6903f230422ecc1711bfd15b650981f7141d112e1038ba6857700cc0ca42b59d6a0ad4684856d0692386418085d90606372c22586070c7e1f3c6108c2705762f740a786f5063e1df237ac34915220bac0b7816b02d220ec09b84970fda1d2c22c80d11b26023405786f4856b3864180856d069234242ec8c43056a3092684c3011c3217642b683491a1239666128c2f050231526a7cd4f0981342670c83010fc132de5148b9f04022d4a5baccb709211f9612c83528e8315640f6405d80c6017400a456d86061f3c6e58437089637fc41d874102ce02440b18137092e0bac2b68841011a0fbc0a68df1016d15b63038dcb1cb215b431047419c320c046848dcb086e37fc41d877d1e160bac3be8f0d16ea3c1c3a087e504fe125c2584f0796ea3c1c13f87ec9e1b1df418f88069e170bac2258437025e033478388069e1307540ca4f07892e04e473a86710cc93c1600980f09e07329c67f808e9a13386418085d916e117fe282819688db00c4078414f8a3a34220a3c14708da053a28ac5150bfd3c0625385750c413bfe1e38469097d3bf631f86410bf235ea77dc037083d34ee17d814c8073117424f8d99007236822ecc2710bb6176431e4039807203a222fc45f1a7533fe0188035083105960f7808319fd042e083816702ca042c6664dcf9b9e1902766c0331d993be603a80a299530fac6544ef78d3a1a1277ac07f0b593bce21c84490729041e09e810702c53bc62f186f09d1f3a3c1ac4eef84e2176c3124eed802607ba775c4a90b0a189a003c08b000d3ba61198ee7847601e40f94ee58afa189a771c093016d3b2607c8ec89dc320542f187e49dbf396426784370872369272cc47f08fa0cac72c832b0c793b062508ec09dbb034c5654d5d893603e46ae46bb86d61aea76dc1eb1dad3b661188cd704753b5e76b8ed917e2) (q (ReplayFast.packedGroup 6 0x36b21b2c365083d241e2508401099919e609c82f5120d1516046814c88f719e40aa44478a8a167c1fd847b08fa0f4c223863a974f03346ea4ae987e61332548c3651175299624a84c0945f0c640ab4a058de61c3a4cfc139120d266e09c831902a90dc62fe8370933301946654995810e08c21fbc46307ee132a4c9c45d1a41264629281e08a8b167c1fd8ec70a8a132a4c4c5fb0c75261627e853e92fb319414d8bc290f321e429f497b83ba34b40f2497385aa0b342fb827492e300dc49e496d830e0ac24b5ca2f0559259e26e84df0c212586063827492b720fc191880292a30a1462c494f84ae0d524a5c04500cd25161948e1c82130b3416a810904e9250607a8e94927f17ec320437386e60e5a49ec50503390f661bb83d8919b181c313460b8466182c532436f896a0dbc46641df83be079249dc257069924e6194834c878310dc1e041df83be01a249bc329069d24d6014834b05aa0744023806a9267011c0d94931831e0ac2496c47302ad04b66b0812c92570024005809e924f118c1fb8cc2924b17f41ba8cd492432edc76a8bf8923f29542088a04923731141008bf4923310dc73949178206013a45fc105117e04ca48acc33187a1044574491398e22c042088c68921f0114014806a921b081c783490b81f23ab2483c3191aa1241617f8c268a6b17cc6c34493892614d247fc2991e2523d624b8e7491e7128454848e582022e9a46fc02d1e11237603f81ea91b7043472e46cb88aa395a108c2111a4d008e01186ca8dab117436a45d988ca176246cc16f1dbd235e0828c0e9187036446148d58cf2055a2dfc4bd07d21b4c37985be91a305c46b948cf8bf217d46bd85990c7d23362048d0c9197355c2398d64918f015c05c48c38926114474148bf886e0b4a45dc45d093e366245cc2ff06a922c625084ce915f11846cc412182421132454c1d5033122967798cc8913710b40aa417b82f6112c1028a3090b7126c42d488b8bf6222a449c1d71be522360eb877491170414226485b81b204e46ac476f821a0b52381c0791a251b5624f84188ad7115438144438a261554273424f8aca16ea113c4651a99076609c8d5a82ff04e40bf41858042259a065c0510175008625a84b7049e061436a8f2b004209642d588c68043061412783110196237c7958443088a0b44136876f120a00844468243126e243c0e1889b038a224c49e8d3103b100860c2824f0622008406588df1e56216c4634185830a089c78f8347096a12e405288ca844f12d425c80a511b106160c2824f0042222c1138247127615ac78f488b830a093c794888a844f25044be823f03fa07dc0ff89311186246c4ca81cb10e10616127822700421f1c0c2899b048e2512443c519039614047484185896a12dc2d582590b8a1e640c288a5047e24dc0df893c830b221c4588184914b24cc42dc4b5096e14740d785af0012216a127c0211a4e260c4cc8f2b114a1dbc0108209040a093c46688a919d234e4467824b11b9093e1278249117234e445748b9923633a449848a5914a26223b7c021096e12e445c8f0f0edd22e601084b71d61229e0f581ed0016216a452c4b70972242c1a38330913f024c04b878c9137226c49c81fb12f5226e0fb8205127d22460238066844f0cd425b84b90662089a445c983128a07fc4cc4887910e222c48c81b71259222e0df81c51219221e493896d03762452438c0331a11216e26e81988f4701e40f547758a02157e0198198890b14640d644818bae09a20ecc51909fa139a0d8c50103b206a60168198830b224448a889b038e25b2038c0470361008603881b5088612dc22284b900420bfc19886d512d6254410f8185122e06a416a40cb896e12e47678775101500860108f1f019506a60e281c3130a10cc44f4185836a25ac48b81b7038a070c3d140cb80421b544c440a9910e165c43840858a3a06b2010c96711aa3cac0548071036a09e425a8485090212dc12b85ab0042061444589731236064411081a9010a264c0e488a7008e06ac033801501ba032a0d4c071036a14640d7800f001206b425a84b70b56120c24081930446157c273885b0351222e79588d504f201c40548021096a12dc12b85ab1116234445d88f2911709e403880a911aa00841278247127615ae1a388f4830b09e403880a9004212d425b82570b5605ec44681850ad6222c0e28247127915ae03884b5096e095c2d58185036a14640d780470ad6070c445c247126d15ae1238892830b06d40c28972804312d425b82570b5606d40fa820b0422083c0108973123606160e281c3132610cc4534021923e06144b88021117106160da81c50386061402381af0a3222fc0108990830b222c45280218042151c27b81850d0a192c2b5488d836a235c46681c50386236c219888c91ab3cac03884b5096e235412b85ab11c923ce465834711b1239647288f311ba24c411f894091e723cc126824111a123ce46782471241239610588e51266093446b81b7119923964988973036e246a46acf2b00e223544a58925037e256c126823f12c23c8c49a48df8886111416a48a1809206aa42dc483096e12e42ee83328dab3cc425b84b90ef20c9440f40a99e4e02a436a89888f0b151c2b446d58daa12d425b824f0f0a095c799478589721e1418d83250ef11e1625b84b910b63cc43c2485b896a) (ReplayFast.packedGroup 6 0xec77d4f8780ae0f8405a4f858bf60b52237c36b07c20f221e5c46f0795248e4a48947056e248a7c1c94d0c2a258a7c0c6090bb93dfe24b808d09853df606984129bd70c746d64d6b893635aa08acdeb02293dee17a83409ef3126c06981489eef05bc6ff4f7580c604c27b9c093105d130e79f84c29d533aa405c4f71812205a4188833c9a77023469d4f6f811a02ea7b6c3111d093dae04880b29cdf12a42c28e6e8f5b0f3c2d547698f5a1da21e6c10107990e1e226838702652bee2778afa9ed312941af83b69ecf320c608824117d133b61408cec84e709cc65285db09213d961928dbd026a36227b1c06519912dd6041855316e93d861808e0d11760ea43114f5f8156045a7aec7ed125b24b44234f5b820205823c7c7730f2a178c3c74ed5942a02ac4df488b896e222a65cccb916350f8e26d83e299732cfc0fc8a1490bb218442e85e30fe521ee44187fd0bc621ea5d9cf290e8218ea568cbb31daa2fc242dc45501ea04e406c8f2719720a4c42d41b798ce2f3c0db8be892fb12a465346e795a21b9c4be4db383ae36ca658c3290bf6351c65d863c85af0bb416b8cb09bef126c6fb4f5982be0292676c2e919da099a1adc01b09da0e04208835b1cea14c27abc21f11bd3d5627b82071dcd2ba62508ae89e1f127417d8f0e9c270cac0b5810111ca059c6d28d9d886e3cea6b3c32918e934b63018d6699ef34b419e43cb88520f2a62dc2f50c06316a57fc3f31d9d0f360b6846519ee2bfa025c16d08ca043425985fb065a236c7098aff1a7a122c266844d079a012a6a4c04d035d33de79d81629137163444d4c5b85b635225e6cc81179e2ef60fd8c1097770c7444d8d9c96c710fc21881308aef15dc2734acf89f22b3a57bc4ff06d12bce1bf8358959f10446878cf70bd517a620885e91a1d28c60fa81ea94570a241b8c28d16490a7e082846706e10a765b18a83049a2caa14dc08f050f01dc0b04285801e002c0354283850a0a6c515829d05062bda142c287050a2f341468bba850b0a1414f8bbc850f2b3c569828715a928ae14d8af305162c1214dc2a105360a2462d4067801e002c033444b889628c410481ff1455099e2eb8266830713c40c14f5397162e447a8c34316cd3d3e08686431b93123c0b4411985b60462688c45b1b91017e2338d11002a017c1c84f4d86560ad27a5c0451df104f6193810d11ca05ac09e8f3b12e610dc37782d109c609d26e8c1711ba139fe0978e7f025519260fd8d1481b7036c324835c9e930a245b84f4793d20e0463c4f458022004c0514f43829e147405285ab0b5234cc26e8d7a9e8303140a04e2f827238bc2614f3f984a02da79ec6870cc63cbc26b82669e7704cc0978045005601f279cc40d081203c279bcc4b0b6e3122096c46101c604b2310c4a70c413cd6275850f070616e42974f3380fe07ca5d5c00b014528b65d58a2c9bbf11846ef4f31864e0d3a1ebc3d307ae0ddc04f4f2d85c61cca5d5cf2d14a2080c5d54f2d840a081c5244a2d976e28b41048baa9e5734dc7454d8d8c0e363215fc5f3057d3ca62ad81ec9e4f03442584e578d72328472b4f25894e181c3104f23962a31c414a8bd69e430c6c70f4dcd865e2bfa463c3eb118d190e2fd86429adf0f241e384291add10ae2fd81f30ab618ea0acc15902ae10ac216847108e60f2c6e6863495ff04040b68166803300642758afb87020d62427c21712792136427884d07da217a568cafb15fe0a74568447b862a03fc09c847a9bcf379c75f4d5f8846357a78fc4970981398606984b086730b5c19c4e1d8d72328473044218cee387435e842107913c7624a84c29e0710247814e938bf63a4a1f4c3e907713c6e3668427864a109a496c5e3106d1c6e07f871a884f32842138093125913161f584c49e3315fc1ff83bc913732846bb86310c6611cc44d45bf8a5216fa213cd7719420c942138e9e9e2f00dc0ce436586ca0672789c6030c311ede02b87b684e71034205827289b313642f34f1186ea0f521ecc39b07b1046e02a811a8e3717cc38d4f0f8aca186208dc2dd02353c261928c369e0f067c16a444988920b52779c1fd17f93a762cf8e9c8197021c065484f87d60fbc4274edf877e0eec1cd84049d9f0e6c1eb46498c921ac2763c40d081609da758c56519013ab61cd83f507793aa602881309d3b0e6c7544d79896a35e21b3c36708313a466338c6f03fe301a405ce091015398e04a8e629d0714bc740c3591ceb1ab43714e61812a3982084c1a7021139ce049858f1cc139c604988c69ccf0e6c1f88e788e7f382439f4e6580a235b272ec5fb0652190272bc0951cc9387633b8ca10d7a1b3477f4df587360fd474e4df386ea11326d4c4611cf5361e21b8e669aeb181c6ba4d6b81a610526b2c30512d9233e467863c9ac300346adc4df04e935660fd8b449aaf35ac661833a9aab031c01b80f0930b35544c286209aa3081c5b04d3183c636a40ee4d2d9d021a92690c0370329344e4e68b2703722cf2686cdf51b4134262be830699871a843338dec98d30244660499b81ea266a5f7c145145120be1928156904300c407543e98a06161a1f1c4e10b0d0f761f183e907ba20ba1f1c82107c62092523ca4704022fba632c33d15d605323a1c0f501fe1d0a61ece71077130ce03180e10255136626c86f6984f0c647424bc38632)))) (q (q (ReplayFast.packedGroup 6 0x13d4001820103ea14041d88073142a28645018db3022609e41518a2700d2285a039c1f50a020ec400f84f50eea3a5c0eb827905462d5c55c8b6516aa044c034c411004b02fc06d4017800a008c001820103ea1a7400b89bf134222344e4401783ea06c45af8b791eae2e6c15482a3158600945b7400580460d5c00182011f2a07d4002837b07020df400b80691636283c4dc8031011e39f41428a7f047e1a32034c037055201cc50a89bf16ba023c1d6800f002601a407881271b3101ce15480371eae26844e38071811e0eb400980f1115e03a200bc00507020dec0118f95002e2acc4da8abd157207540168f5700da01ac1518919008e040c55d8ab505a606fc15b879e807b198c34682b704c9005e7ca8b27000a0e0401184f506ae000c1008017007a10440388a15137e2d5c67a8299036a0734595850f0d261ac435986fb0dca17ac2b2852c80e300f47ab89c305321fec252841e807b2d947ab89ca802f00141c0837b000608040fa801716ca272c01e8a26802f00141c0837b000608040fa801713862d5c50c803d83aa00b47cb40178822008c151800507020dec27a80030402005c01e8f9d142d00f62088033004a27040ea806b00da39fc023846100e22cb2012c41109ea3e7200bc41109ea3e745aa40058046000c1008f95000a005c58d8a1519ea09e41548b65004a2ae200bc0050046000c34e820103ea005c0198cf504f20aa412d83431cfa00f408580930ef900f6542802514ed005e00b8a1d0686096a00bc23d048a090c5088a251e2a27f2002c00304023e540fa8005002e007c01e868d00e6283c73e823f14fd01ce01e868d0402075411f852a807b080458d89bf039a17a411f8b2a800b000c1008f9503ea099c26b850f007a2c6c50a8b2b006607345ab89bf16ca001413c829905023a5c55c8b5509be031c65282c701e203a42308132807b099c28784d7000608047ca81f50c8e1a3401e81cb165e28440198b3b000a09e414c82811d2e2ad459684df018e32940788da901d100f67ca80030402099c1ad850f0d1a00f403984d7036a13d45078b1f06b21aac34c86450ca202f402d811102262acc01880e904f20014592435b8dc62c9c28781f5039628441ad8a808dc7143c26b8b1b142a2a0c2f48b2b006601d4024852b16ae2d94002829905022ae45aa80c700291a767ca8b2684cf13d474081b504cd1a3632389bb039626e2323c1d103aa2c5a2f4c1f516362854541802d1cf914ae0fa89b9134226ac1adc0331cf9099e27a85308047008c0014025804a13d434e8acf0bd21acc2b284d70dca14aa038c1bf0f75008e0ff8b8a800b13d400f81c906b21ac435986fb0dca179c2b284d480072d0c3468b4909ea008c1bd8f95163207d41ad8b510006191c0ca8197006e00b42808ab7137a22945a682990392044c39540038ac23e5458c802306f61a345a484f506b62d440fa8f8b168a00cc3ba82930c2a06640ca8b4d09b61b8c55b82a71682175c2f386f70dfa1a1c33186b3000a2ca41ac8003003e099c4de82b300e11b8e0128f9e86b73e5458c86e3168a2cfc0eb8b4d03962ca4287868d169207544de81b50ac22d44149835b0c2a188c3ff46e3836a1a345a484f500460dec7ca8b1903ea191c59f8db31eae072c5a689bd16521b262878a128d3b009468746478c8e0aa40128ab68d1b3e5458c81f50a0e1a344de88a9167d1a365a18b511f2a2c640fa8ce30d1a2ca40e58b3e8d1b13cc7ca8b1903ea338c0da802306f600fc3468ab70036044c02d86510d3a2cfc0eb8d1716991a362798f95163207d467181b50076141c0ce802306f60a9c5a082b7167e075c5a6850f0d1a0e62011cf95163215840fa8023137a2cfc3dc81b503ae072c5a68b29168613ac2878fa11692141c01d8369033a103c13c8b510d920ec41538b451682185415b85eb1e5e1a1c37b46c9807607d4283819d16a20da42528ddf156e044c3ab838316960eac7c582a31682110605f8cec86b709e41c084eb0c2a0d6c2988ab70dc60a9c364844116813e867ca8b1900462cfc3dc81b503ae2d3427581cb1652143c4de8381142714c437186ad8d5a2bea323c2a9156e2d443238d0e8f732cfc7ca8b190ac207d46718b4909ea1ee45a685011b661dd40cc8f8b006e2adc5a886470d251ee601189bd1f2a2c640fa8ce3169215841c08a13006e06545a882a9168a2d0c30a81c90c461ee2509c023137a3e5458c81f519c62d241c0801f09ea158455b8f9f1f16284c00c864716a22adc4de8b430256044c14c87368c8f2d4420886469f3f338c5a484f5006606545a882790822343c35886fb0c8e2d1430a85ea8c8f0a8c5a0864716852bee00f8afa8047008c59f4f9d8c8e1a4a011cf95163207d40d88b4d09d600b42b088df115207542838b5116923e5c7c58a1305460aa40114ced856e33b27cdc0691f33003c0474f97850a023a240c0bf09013e560fd8b52963f2c7c0fd8b429f271a64328805a9f173e2c50d8a1303fe288a7c8cb19164607fc5904f8f88222e4a6accf8f040a35627c7cb4f03ee2e1a011cab716822d0c2088647004522a601688a89f1b3e3458c820316893e360fe81f916411a3634685309f173e2c5a781fd170d3e2e104820116893e261518cba9ee72d841008b3e9adf19ec38e86770d7a02542c58d6e9b7b3dcc09a8dbc9df7) (q (ReplayFast.packedGroup 6 0x1b966e8883a897b040c0a9c48d0e9620ec06888d90efa04e407a86eb0cca19a4650866102a6024404a84d7106232fc413410385f21274303848f097a1d2c06887150dca1b3c36886d9125a199c330865911ea040c3be8807065604340b484170122231c41344bd8c0e123c23e87e3170a12f2461c77d118620da25ec2f9093a180430b892d0efa118409c8b6b082e1b3c25e8826970b0be4388866d0efa230c47a8837019a2dba5c1c34f06a6094c1864b4b86522d2a5bdce5d0b3e0ca42fd848f021a382c0b48f45197513fe27f8d988dfb1bf42624a17942e0cf25bccb790e290bbe17787ec96f335f419e4b7784fe2c1a177cb4305de181c19a830916ee178c6424b7796860bbc30383350612319c5bb82e10e952dde5a182ef0c0e0cd41848c67190a183423e8281106e2dbc4b08c5c96e711746d04b6f88c236825b6c313100d2dae24e847d0cce34325b4cbdf049a30ea5a7cf15127d2d360c5858304652d2e0868d44968b32f44144b438c0e211a5a0c3f30736390c70b4b3b81da3a22149c29305221bc20afc15f02ed086e10d8d268d6b1ad42964b39890e102423c8ceb07120ef259bc40b0aa614142734b3583ea1d02598c51d035e003c2d64b2f8c2a2672297ce750a5d2cb621d8431072a0eac1cb4b298b620982592c4f10376143c29747db8bc61f6a58fc5c3163315342d44b1783a210ca582c0311e712946204840d104122564718113112928e65288b05147207fc5244b05841208045f84a5194a22fe40fe8c38948f291c6154af38272180c6de4ad585ca1e6a567c19304712b060af83471eb205cc0bb846511e523fe1c087f68dcf1b9c55a88ff15a60a5c58249b5936a05da55ccae313b2044c6034ab58dce23fc147829315a9292e06380ea923f247c5254a998122231a42dc49b10b52a1624b8e2e8d77116c35d4a81820a3e1253fc4551ef929de2fd8bb294a713d4579464989ee192210bc2171a0128d622a8d6a911b08844464871845e21c2517c3e71ce528861f38e6286cb12941b24a1d89463b9250cc1391a75285e3528d971d7d1516178854493c300a473e4367894a0d9a4edcc4718a916d62da880493a7276c4e98bdd13b727844ed81c1185127860df81bd13c1282e254830c9413065c0ca84dd1d95281e5048a0b0502281a509c4f71e19272e51a8a53049a27fa4e4cbe3189a093454c49c7821a25ca4e2cb8d169e08f459c49c389be38424e0c31b1a59035e178833c8117126c04580d7029126f604c8a2e9377125c37249b981ea3d9235dc3e10d7526d625184d11c8211940b949ab811a02da45fcca3117e32624d0c4a11afd26162cb831b0c6522fe2088b12816b014405a48a58272055a417c3e71add1fee6b186a28957026441743378d9e199c25583370ff5224e16d84aa8843034c08c411b892e04e41f280950842387408d47fb892e37823f1c32b11c918be211862e8f930cb47a747bb865a34cc0868dc88897025c05c417b82f6112a3dcc16f099d1cae24d832510b519fe6ac8f9082ff0c940bf44838912120c22645678a8e13dc2b3867f1e1912fe79f84be8dfb309446346e585f21c540688e2a8dc7082c45446e181e21b1e0048baa8d6303946e946ab94ca108c716469d83ba3af40f2469983663362349c0f91d711a3633084d68ca3181c4c244d99ad63df427c84d88c9f002c0ce464782de35ca2f5ccc5028d17a60498e308b371b1c318456b8dfe1f222b2c0ed1595134e1fd84d28a570dac2c580951d5e3a5226bc45b1b691356196893e890312846e84441893637821ebccfb1e550f2616d8d5c875b04e42b54155827223d469f815486bb364408b435b91260ab2163c6091a0d0aa64e187a1165d0a8e27185fd04ea0b42142c02b1c99099e194893f0b363a4a132c05706d6025c1f080b91bf20f2208dc1530d9a109425f410b87a205a2081c4591215036e22c80f9023502fe24e82f91e4d02f61fc8e7880e73bec0ca407188b201541f280970172194c32b86b90da63bfa034c4011c19016e24d8e60807b04e407a8ddc804b05cc6b94023894e348a002c3d70149000e7ca8b27000a000c5c9401b80660aa403840038036000c7ca8b67007607d4283819d0546338c0da83b1040222a40e58023007a0eac4d08a19144e280c50b8025142100f65bb8b6d172e27cc56080251669008e0fa8ce30396075c28388a90076067415181b50762008c5618b9b16de27245bc8b37004b044c220402383ea338c0e58507115200ec0ce82a304f206d41d885b900461a3455a8b3b165a0e0c26a86e10cc61202011c5b909d606d42878023138626d44e0803d1cd9008e2878383007e3cd437086e50d0e198c32781a300460adc55e848116f5008e5b480171575006e002800303fe15840fa8f8b17022d645b9850719c622a474b81b503ae072c4e28b851662143c01f83ab17060e0c79a86e10dca1a1c32781a3056e2dac1538abf002f044c00d805a800b3e545938017003e001401184f5000608040fa806916be28845bc8033173600941d882a909be33d40da81cb166e25845b78281056e01cc07680e9081e02f41ae8f3d0d5501ce59b8b7916de0adc5cd828100a20d5c45288bf0fc60dfc5ca808f075a004c45780f0804b2e6c5bc801f00a22b0c0958113053200945b782a30e79009620884f5004901a600b801f0046) (ReplayFast.packedGroup 6 0x20ec26086cf0cce211c17a814b026e05e446d48939126201a19bc77d066e20ea35fc49b1b7e1afc53f476f8bf60cb43b74893912620ea55fcabf170210445c44b6996d22a4a687c14701a61d2a532c2f10f9d02062d68ef501011c2e3858a649947328c332404d820212dc02682d49a1b168c0524991856e2d52026c04d1ca61f242448d370ddd013619681010a3a3c540d78169009a122c445419f812e0f9c12880b90b7a067c028899096ef0cd41848b8b066a0bb45bb483981b23bc2416c2eb1b190f761ee883907ba208c1ee83df1059341e2c28de28233034c22a81190cc21a8c189c3130679224e07c8892866f03d409c8dad066e1c5204ece8d013a0052638c05707c202e2264c09708dd120e24e8c710a89042e658832d021a17ec1fe84c91a661354247810b0905340e0b8834e8bef17dc1684d018606253a521ca7314d207fc5214bb5891a1892467ce7d1879174606884d68b5f2ed42e888cf073616ba67dc08d145133d6193834a95ef0c9c1a648cf8ba60edc57b83bc897b12f44674a059e1e28141274cf391ae39ec066805119db051c6f880ba99bb30fc1a38c7499b312747878dd91a75333e6338b0705323212658ccb111b52e461978b90998b125c75f4c65811a31922d7c39d0b5d15462b18550997f095c45c49c18952181c37cc585060a18a2315c32d0bf633cc08081690df2122c03180e11cd6222a2bbc31b0b1a387c4e080d70c6216f42dd85ef0be21814275862a81330264734456f8ade15da65dc1fb18a132c62478d3292770bfc49d4cab85c63802654c6cf1e3d3296175801b029604dc6c044b1864a12c2651cca1184d05fe24b817e993334ec638c4731e1d31861d5823a977f0c5c5df4c59811a0bdc0a6489b864a226a626c08d14d11c160b684651cf61c1401588d6988f35c416d8de4985b0fb40498e7119ba38ca1ebc7a314590b2e17f8ee885930b2416583d6984316342c78876980b1b545e2c3ab1c192dde5bb87e6977f1c5436c86a71b151f6e3ed87c096ef0bd43f74b5d93d22f3c0e38c7e85bf0b7c56a4af995ce30b41468c2085bf0b8416f872e95ab1cf456a87f285232d7462c8bbf052e318213dc29104f62dda148cc5d05222be25aecb5d178a0a2c6384c01927a188a5dbc435086e148a5d2cc3f1de6295a568cc3f1d8a2ee2490cad112422edc0ff8ba492432b4410289208c4f01e40f88ccf0c4d256e4ad877a97ff3b2c0cc4bf19a4e3ca43134bb58ba2144c2e94aef894e36ea093c4db09ba16ba090c1271e7204820f5c1eb03da003c00984e109ca06bc13a82cc8023004400480f095c301e400a4add88c2282a4b9c97305aa031c48c4adb80062d8256bc7a314ab2c6c6a88a14853700a44f0829a948f07ac46e808181020582522c0ed1db9282e6db8bb480370c0c00d87ce883f129c20f43b187622b74602828d17fd0ec61d88ae104fe30021d8c29905022b6a00dcbaf00360c041818ad70692193c5fe401b811a006c1808ad707623b3453a829914b50ec60f38ad706920c0c1808bf1188e291c14c8a548037079c56b834906060c041d8808d15de08b400d8a45148d006e1168db700363adc03d8a0b076d0ec6180830315ae0d241d88af0988f3a5c61c8d5a87630ec426f89608c9f07b40f584dd0c9d2bbe1a48ae715cb2b941408aee985730ac5dc4c3b811a051a5d8c4270cc92b5e56b8baf86021fb2566c08d0f310a265668baf15ce0a246104baf852a09f45724acd97622ebc5664c39802600340474ad786922ee456b8c2e98572ff40fc8a56985331441038a5696eb002c782461f8c3e18745ba4c2582462fe601580e895af0a5c62a42a19e460a8414b829915ad0a8658082a117892fc61a48e5884e309c413784e51dd92bde01a8af6819300440648e8a95030ca454042a980aa0b741544be384a61e925efc4a109a12f761f78ea319552b1e1f78f3f19552b0e5628ac70b662b0a5ebc045014a028c09f88e500cd2cce1208b32976735cc0784bab89c6340a5cdc7110cda051a5cbc2530f512e56083810d02ce271c15186ee972700f44a24b858b0a12a476f46df89e61b7a370cf450dc1017602e812a9707125c2a280d71efe04dc0488e2096f738dc4f946ab867a1a7c3528d771b2e1aaa5b7c2ed0fd92dae41d8caf106d2d7613e828117ad2d2e1a182b4949703b452582ac96873dcc50a4a45948a0a0452a48c7808a0f3c46347858b661e12463c07f01451d865ae89bf015e2a0a3aec505044622a41d4822319d6338c0eb8396830313c40e381808e1b02c451446e589520ee2116c505045a0ec2360c75d08a211543b046938dce25846d54671847a2fa225ec60d0c1e16646e744938012392a177c1a705a9054e0058e3a82072174642403d85de206c0818841007a2d0c3f684930222054a249c47d0dca1d2a01ecb430fda0be4249803d08fa12f43a5813916de033406f88f5196219943388806807b124c3f68b430d26116430687a90d820b8c138803d16f61df2349c1110976181c349880706522e0c5bd81748d271a4c3f646c188b212743d482e3007a1df45a5880701f232a430dc417104d12f6247874b0fc61df2249c7ed1686180417c849d091a11f441b85e301b2114420a84930d8a1b041ed866f0e1a051c30d80870ac20ef218fc31f0fc1040e177881b0fda2d0c23e8103097a))) (q (ReplayFast.packedGroup 6 0x19ec35e871d04d620c402088411bfe0fec4da404180a60af418e8139184e19ec38e86770d22024c020833502a20cc406085350b1a3c8440382510bda041478342e59616267a135c5971e120f2c4c2406f857a0c7409c80b7177623542c48091012a2bfc41840538efa014c05b80c108ca05b46ff884680a71df4060806f03ea0af430182f5063602dc2328041093605b41358d53019a0cf42cd84150d3e1a842ef8d770e1238b478985f10a8e014c36f426b82da0cd45c8406f85ea184c05b82bd09360cd4037816d057e224c632876c81af03340a340c18e96101c15e80b701a60c6c06b8305022a1ea40c3826b01822102135c57d143a095430540c1880e030415e80d3022a1ea4309831b01ae201c2268187060a126c20787170a6629fc156835704d635944108e6e822b0b9402a81151b89050e09b81431ed605a206bc7cf06da2bac06b44078e962c2c4238407057a0c6c30180b7067a166c350859708ea0fec41844079616101a257c827085a135a060c279057a03043a542698ee609a43ca44758936199c29987091a1e29fc789808706ae15841dd44079082034c17482bc8183316c06043c985d2201205bc83b057a32bc05b8b6f067502de15e83c910762c2c17887cf063632bc36c8659080e15f423a85890b2e20c425483f51cce3b3c70b88270122021c1f580b688eb0bac58582f10f9e0c6c65786cd1aee11d43184407995e1b346bb88410b1a18c43008b8087930af426c883a857f0c743be42bd80822122113c207143503062578455080e0f2407c822705b617cc18b86bf0cba197c330842f09f21a546bb8533057e030415e450981a62c1a274cceb0775105624d841489b332bc19dc6d90d4e0bb618d833c85c30b8417680d31aae0cec21687fa890712a473b43138a6a1c4c18940c18a22030220ac33d0d3e1a846bb86670a6637b4317841488eb180477544738b0a188a226c0d305d20bb42c6831b08aa126c7908631085a17c42f784730c0a136436186c50de61a9c326866f0aee108608b80b11ef10f7e6f68d70878f12845a043c587e638a21a0c44d1a6e3522134c31b068103062eb8455095e126c20384d90bce181437b86350cc6152c13480c108e90db65328c3b0f9d0d860468b9b1e1d0d0617a849b0bc6357c75942e98636014c661833c844f1154210405b8b1a0c6c301859a80a7163418d859a8083014c5b78227008204e46518df68083016c02082e9062b37bc3be42e98efa103c113805316de0cd4184804100b605b44968b888083010441d822705da103c46141198952341c18386248083089c17680d900b6040408c849b1076114465786f10d9a1b3c36c85e50d72199c29986a70cb237dc0a38413026e11c409d8087011a0d5c7b887cf0d5216145c2884107760dec1f783f1000e02e441880410789046602982e9062a0bb44cf8118862b1ffc33c877285d3014c01e8d331059089e02987ec82331dcc3c888390f29014e029811900b6089c0258315019d046602d82271616014c02580cf933e1df2029c83b195e1b6435386cf0cce014c30382270952016c08286a9093621041f780cf0df21f3a067c5451706224a029c05b044e2c2c08282b304f2126c207883b16d6211c36686cf0db21ae433387090d4e19641b085830efa0cb43b78d4704d60db4045814d0296022406680cf00a620c41cd8df507ea3a74785811880a70d0408883e5012e02e47548467104e3a94029869705d10db6113805b065a351c135876f0b62041424d813708e211cc0b486190c2e024402485df06da0e6c6fa83f50233026c2ce8435002a0464377436d90620f7c1f283c5078e07d41b685930dbd0d8602d8227081e2dac36986f30d9e1c24333884710762c2c08285fb056609e4088849b1082285c1f78de709060c443e78d4705aa24fc31e826d0a3a16243008d7b0ae616f42dd861709d2064c29285630bbe14241b088270a52149c36e82e88b0704e45b586cd0632328445289bd01223a744184227844e201a18ac60705d63bac53242279382016c2c1822702da126c3038b810f9e0c543be4d1788f61e4a2c1cb0b0b0531c61f983fd10e602644344583900e160c02d89c102da31c4760884098e3016c4e08b6d02da0cf434f86b908ca31ae25086ff15d21334413883107b60dac04b8e2496170bd4423458388f61df22b9c5830ae50c5618a813905e231924e0cb0b138220b25c0c3051dd520b64168846961720ec5b68a6508a2126c67b482d96da0bd4207833d0d4a365c5b543df90621f3c1f28b82823303847ba405b8e96046402d8b6f16160cde01e8d3280b7046419b805b05ea2c2a19bc11907be0cdc223832d021a34cc26a847d091e16242018169012211be413883108de37e463843df82320f7c5c0805b908e375c188805b105a0cda5c0c2f507be2c2e46d8665133732844cd877c91b7034c24d814b112704e43be43df8232383c4238119066e043419680d307be34cc26a847d091e05a43b78f4307ee0f3c420882707da2c2a1efc119066e043419685fb081e29743b78d3309aa11f4247860f0a3a05a42d483f7079e0b4471e826b054a208463582f514d202c44f4411982321d2a04cc3df0131016e02d877c82330cdc4498119100d224e17582f51b1a211a360c4a107e6385a19bc74b066e1d2c20786c1066a126c06988931c1e) (q (ReplayFast.packedGroup 6 0xc5419f435f804637bc3bc435182de0d4219fc72105e20c0c17642f585ea1f3417a8731061a1f4419f87db19090cfe01188d10f8d0cf60438e388677178c44443398bc60cc219bc02310390cc624e8d428637008c3bc42f585ea0c6c3a483130ef605ac1938b9504a60d4a197c4611e750c6e18d874a865b008c3f3431b86321c143be43198046206a18bc023103d0bd617a883a8627008c40b42f585ea1d2c189877706261e04199846502e20c5c12b83528627201c424831308ca05c418bc8410a6a1c6435e8c6a8627040423281711ba2134c468847f02c21b8460742f580460bc43bc832f07990bc6011874485df2cec41b42ed82de2e2a174c5fd05dd0b962528f0285bf12946ef42d780160b5a16dc6031e1d0b5e1cf8c3c857f15bc1db420d866a0b7a0f4c4eb0f09067e1758ab483030ca46a3401d803a0602098c49b14fd046600f8a52822b1184172410b87ce14aa073c467070d038e24e8a1881af3b5454140419b6e22ea011c02300810326049804b812e1e2a011c0c90046117402583351b722db4073832f01c62f845b7880701ae05b40808dcd19be2ba45ad8b7f1a7a028c3d6825f041a01245c78b33168d038e07380c900962db408582eb14ca201c3a588490b0a038a085c0e7004611746dc804b132603340f4884881cf008c0648e0d1e4a0ea445d40e3988e18046ed40d788f6345c189879681932c2c064802308ba012c5b680d702da241c19e869f0d7231ac42040d781ae211c3a582db01f23dec35186611a22186a06bc04b100d033e27f853e8133039c1b3405f99fe301461c80e88097012c020c041106d012e04c8847019e043401180d70bf6012c085805f10821d2c0718831012e163c20b846e81c71d2c0118cd5093e11741b78377104e0fb402b8b7a81af0bd406b805b1091035e42482f5093a008c18d860305da166c34f86a10b2216546bb8709017a38b436b8f13011a17bc36f40cf8132032606487950272017c4418023184e19dc35e8c711c19032617a80ce817b199c06b89928133010441b80990046117419a80bd019221240b98d4c819302f47078848817b026405e802308ba36e406482eb14ca16146ed86010efa21044dc874a81930c6c011845d1b72264c20b80cd05d21e4c3b18867027203d4701868d0ce902f6011845d1b72043404c831b017a0bac532858516de264c6ed8a9110821d2c06686010e02163408a8631124a1ea438c8831030e195c34886f3033d02f6011845d1b7202f44c94099804611746dc80e308be04646f786d50946132c47983a10132117420484a30966181c2fd888b1312124428d80c906f2003c0a0411997c22dbc01180e31bde1b541ab845d08be36e418d833d0d3e1a8c6bb86b7133e1e4c3c38f2107da108c2148e650709038e5f0813101c6017c011845d066a32f447980990c0e046204cc8850f2e21ac43a8139184e392404c413181c6017c0668be116de0ba44cf879281c7017c5f08e0f019a038a05ec0cd0179038e5b78849017b0ba4420405f80d2008e011883a809b165c2644023808220dc05e804d083602f40268be10fda2dbc011813100be201c5b6833880bf038c24b86a51b2e1b6c02f8826809b2c2c011849716da33dc22b861a80470afc5858847004609ac4244023817a008c16b8461066e0134729847d1b410b5e01180bd01ca0cda15fc023017a125c5f08e0f16de212416b845f057d0b5e01181311c1e212405e8be116de125c071805f057f209c19d86da80bf15ec1ff805f1ed1008e0118b0b057e1df423d8806857f0cd40bb8023017a38145bb4023817a2f8416b80bd17c22dbc19a817702621df40118849057e2e9c0aa42d7900e0b5c3f640c1896a17f46f9405f873e117c1af83ff01be017a05ec74b017a030441d8deb0ef9030605e83190f2e2f0c44040bd8e960c641968041106e20ec424831b0e2a1b6432c86cd1aee0c5c0868131066a03041788601091a123c3188c370b1220c405e882702f22a640b042f185d60bc46ed857d0f9d0cb6585831910761c5436c86a705da212218bc319062e20ea011c5fb1b62181c78080230b3218842ee8d0886330c6419f431d8f160dac3c3425188e21baa098c841026220ec18e8cc483d309441e4413190820cb45b78041106e0cc41b68131112620ec24b81e90ef90cb619a8041106e0cc41b6813102ee3812098c4d5066e01362fd8105065a1024230888b01ca04c4026806507a218aa1b6cb6d008220dc198837517c22dbc1b6437596da2c2c1b6c33d0d4a365c662883a85af0b5c3be433186620cfe41d874b0e2a266c3664331863220ec3a58715063b1b3436c8d770d4e010441b884110920bb42c6831b05d62c2c31886011b8d0c5e18b880686331d2c41d833502f21c5436c86a7063232c4403431985660b6c5b6833e862f1d2c5df8848860b0a8c69741a5821e069416942e581c60d9a0f4c31903d1055647a81550cce109465442e1847e2cf215ec37519a5094618b8251067909ae18d86aa84d3171c63e42518d3e1a846bb866707bd030618d8b78816f08fc608406f847e2fa2029c54f0b0d0106020805316de01ba029c0b700a61df46f782bd06360304170874a818301043f6405380820af405b840f066a09a45b78309080e05b47ae8b8880830af405b833501821194029815102720b9461380930cee) (ReplayFast.packedGroup 6 0x3b9a266c1ab035a003c67844c99e5218ea25acf290c7d0fe648783f91e9512c65e381fb1815124e60681fb179111fe0578a9288f70e0441341ed83ea07b223ac50119f111c653b8ce682c7058c0f2446f805a22421e2c3c5086a23ca235c435086e148c74c446992fe25dc20888e688a7015c434444d89ee368c50943ed847e109455342699822090c63a41bb83762f3c110841b182209a44f488b517d208fc1f6426983762f3c110803304d22fa420d8c11047e39f4553426983963c5455380af04d209720ddc41b182215240fd842913d222d45f481bb116a2fa4287841b182207ec2a484eb047e2a9c0228ef9079e31f42dc86b4885313ac00e86830d0a1acc3258afb0ad231e42dc83ab18f90dd620d8c1106ea106c608842597162b0411e8c748837156438144158a1a27a41d783b318fa31e47a385b709de14bc57d432384220c8a207c3b314d10f264f483c918f1101e692831687ef09341ef43ed93c22a9a1efc8dd154d0f267a38afb1cea0f221e8c1bf18cd0f360e48c668797136c0d743c98b663b0a1e1c0ab154d0eb60dd8b251dee3d521ccc505044622a21c3c20b19690e160f48c82837b06f46334379848e320a1bbc261036e2e5a1bac23f154d0dbe1248aa686cf0ae41cc435f879e2552131c1f504c50cee1268c8286731d4402c872c8663320c5538323848e304218dcac1154d0c5e1238aa6862707e4534430f84223042177cc67179e06dc0e188b513d1094600189c4844f280c50f8411144d05b60018ac482a32e1c1138b2080bf07d412f402584a2017c0a68367004a04440fa816d011a29a4177815108bd0bbe08887f500ae27a4176c0291f3505b60fa816d011a30145344251804a017c088814d01a22c1c0fa816d82a638fc62641638052077a0a6c02503ea05340b18baf060d053602f811101a205340b1801b0aca05340b1801b1ae620ea0b1c313004905460a98e3e829b0cc4012410383ea2ebc18640bf97460c5c59340bd99ba2e2a05ac461106d017e02f883a812b36dc457405f84a200940818163012a02d45d785d9094604e40fa8cbd0e6e0234534805f106e37f424d873b029a0fb43328c7d19421ae41f98a210e7102d62ec80b5106e03b417780d900362b2a05ac5d9094607d46b9801b189a017e22e805e812b058c0b6809508ca36e43fe830f0ffd02560b884651b72025405a883710f6036405f40b5816a0256187817108ca128426683db15d2023418d809519e6204205ac17108ca128426683db15d236e40a8808d063602f440286551cf6323c05a416d8e7a04e40b6836f106d05b622e8e0d11e60f6c04a875882c705b42ec81630e3e2ebc176416382da1764191883701da0bbc06c801b1bfe389c21c808d141a2bc41d783430e4e058c2478de28647176422e8f770e4d05b60b688d102e211942508ae9099a0f6c19c833b0ffe180c7878707064605c40808e5f0fd10cee19c84651b721ff219cc17108ca128426683db15d21bfc41b833b108e3acc19c84530e0e1e1c43281011cbd0cee0b884650dfe36e44218eb308a6219a191c603140a162c3c5416d82da1cf441b80ed01b22c54172c5e30ec905b622e849f0f721c9a081c251004a05b40818139106e126c0468bb10299040e01187f30206023419881f5008211742598a6918720b9430482751b090c6e09c8cad064619942358c58861f180c787889b0e0d0456063846c820707d4187802302060bc42328d8303ea0c3c0208115179e023453483af011e320403c8bbc82db0094178835f063607d4011830f10ba05b45c4431b9ae605b60b6831a866307d41834251804a094441f4317852e2df2189c1f50619094618b874f10021764468883702e2036419d80bf83ea02345648a27187211b204ac139012a26ac32986551cae199c2348c58813f3cec0b340258f9e02fc1288331004a0c4c3f583770fde0c0c1ba809e86ef12742588375819a034c4c98836817f09441988025017e0c4a1b6cd411c6502fe05f836d01a2027e0888151160e054c249809f06e90db6181884686271fc41288331004a2204189836c86eb024c553436d86da20dc1d6833b06060d9a1b6c15111120c0c6b98cdd0622319c171834d04a61da2189c0d101ea04e418a86eb106e1994334849f1942198474a84d710560fdc41a402584a20cc418b831300461f9c012872b106d00960888151004902fe19280be866320ec19883190bb21d2a191c3230e350cc618c836d0e960944468833111ae033441b849b06e90cc60b8883706622e8c3f781391bee3b846568664866304e41988d690fc10dd609c8bb102950dbe198876486db0c64240874e8663178c6fb8dd906610bd6417858b1d2a288421686bd0e32391a128c2f504a20c641b687eb05ea094418c836d0ef60bd4128831906da1f341b783270606319c1a682e317c50dbe409830318cd0db63e7830306da0d9c22e8f770ee10d9e088836686db1f3c088830305de11747bb877c86d7015c02a87ae84a30bd418c825110750d9e41b80ed0a1109461b3877306ce1e54068836702220944076878f162909461b38797197a11743c380690f260944479878a86cf05bc0888647148a20da19fc603109109461b583ed01a2162c19f842d09ae197432f86b90cce09441e1433f8c06396c31684711b4e1c5a18ac45511950bd617a883b0f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc4f4801704b6347c608814f190609145c5414f84a6005c2a685c1029e083c10c8c7d1c3217ec05885870c7a29a401e80751c7e24c214fc0af015631f41d78a6884b72a9c61f801704b60c8c641425b954e30fc05b825313d2005c2a6851d041e16a42388c1104b613c41218d670365096e00b83af06dd092e20a8a688233144c58f40b7816e30fc00b8d1f0232304205bcbe9187e2a9c00b8211016d09260e586ef0a42138428282230332002c78a80490492161c2e58e29014509260e582230af6097210cc54d0a3a169c194814e841f1534695420b8a3a341404241fb83f626920a0cc39028107ee4ea81f913a107be5248a93015a30d20f4c00f1d75076e2548bb50dc9070e7c68a1a803303b428d4017802e00640e18ce9187d070e61f8bcf038600640ed841b14d2005c0e889e91dea0f0a0edc01703a631fc6408c830b66151c0da81db0031070e00b8019166200645e78c811906151c0fd81c303d231fc2d981db83de083c0ed41e9802e00646408d25162e2a9c4f481e904961374381836e83d3095c0f48799040f081c53441fb9906005c00c8bcf004632040e181fb0b66163463f87b504321214007842a83f732046418547004606ec3e3820f03df243453441bb83ea096a00cc019187d011e0e78248803306ec00c85b11822320400b81cb03de011c64141ef839616c42d9824918fd06ee61f80190b62320400b81ef03a6074463f89e90b6616e46418c7d037629a40558aa7079e3d0a0f7cc1119022f3c0fd820b03de0a7a0e1cbcf0386005a105cb29003107be0f782ef190507be6088c810032005c2d9840718fd006600b80190676005c6408c110a9200645e781fb187e06d40e8844d13d1006661f831b041630446408017003207bc023c8b51e2a27a41248aa718fe0c5c023822106df02ac5344047808e1e6218bc201037629a20f7c01719023044105831b003207bc14f804793062604633824918fe07244f487a1008e34ba124c501049507be6418c81182207d41008a69006639f418b40198a92095c6718887049207bc63c8c7f13d229a400c84f504021aba18dcc3f041630445e78c8103f6005c0e1829f972e1e62122c24519b9070e63381c3038a0a7a105c01704160c6c19dc1cb187d0c6e1058c81182215240118017179e07ec3e382390466074c0e88c7f085227a2105c20b187d0a7e63f843313d1082e14f80170636147445a8f15154e319c4f4802306de1ec4105833a86df27a42e380af18f90c6e18d8c108677072463f431b99062e2c1228247063631d214fcc81182215240118017179e07ec3e38233053e22d44f4844d16ba171440c429f804630446408bcf03f61f1c119823909ee152400b8569190632040fd86ed0aba091c5538d2504c231fc2e783f9003a27a212fc47513b9092e28c8540808f00b4023846f053e01aa124c1cb1152136c697420b8a0215020f7c1bd0abe003c1e541e983a608640dbc0091f31005e00b8c3e808707d40f74017802e2fa464081b7008631fc08c8c1103d216cc6418ef5154e092405e41e9836a094c0ed8a6904b207a45e7820b070e320c12580bc84172a9c1268741190507a61038f55075a1f74342837b07d6192c63e8b8b03d2101466e8c83079e0dba0edc4eb1a723344641803500520f2208ccbe9047a02f2021c017036e094c5f481db13d20fb4608804314d202ac1ef40439a720fdc6414017987e320400b8c7f09d62fa42878023036e06d408c8a69041607545e78c67040e3d543e3867d0d021a1411c86870df6097c2d985b9190631f44638aa70086068c15982b718ba16b4009826f04ee09e42ea8c850aa2179a12fc20709a5082e08c8a6917d227a419d802304be3044105808d0f8d097e11f8aa7047a097a19dc11914d2005c63f8023190206dc0da8bcf040e3d543e386850472192c0558aa71dea0e1208cc01718fe32040db8119005233440dd8f6682332fa40f08221006639f419d4017987e2fa40118c81036e075c0ed8bcf13d2005c53482070f8e095411c80ab154e02c463e81191906092c12fcc7502be2e2a00bc0170b620dd4608820f04bd0dd65f4842506770cec5534017810e2fa40db81db13d200fc0118493154e005c1bb849706ea130c42683e51cce215200bc07503b627a40eb8023190206d412a85cd0f8e39f471f88dd006a005a249cbe906770dd419d4365806630e4074836488ff01e410a8eb688eb11fc61a435f89b228f20dec2211d6d0466289835e802f13e424984b109fe0dfc08c8c73002d06de0db8c3e837317ac38a408f83ea023a0dbc1b7037206f45348acd172e09821e8ce45129506f60dc8a69036e008c3d98257159906de2958be9037a27a40db83d10a0211d4293452b836e2fa40de89e90a560f461e88c7e8a57171428085278dc63d9a28dcabf106d0f5604185ab1a6a32d41ea451188fa39521bbc02310bd06e60dc825d04420dda0dcc51117d2106c6418c8100f2083c75b808f179e00d401484f713d206e41e48c7f0b9a31f405783de8a233d9c2e28c81037631fa1ecc3d9080914262aa85a689ff2b7c56981fb160513e66018c6303f62f021eac51b07a913c61cd8f0a896312c463b44d9868e3e2a26ac4d509b22a2411e8a8c89b309241218bd889ab2a845f3823f1811124e2498c7a85c70834171875289a7143c278852d1dee) (q (ReplayFast.packedGroup 6 0xeb60258d028713099467a438784ca2b3a1c2c26512710de6025894e86ef2f8456e437584ca09d21b7c04b1bf90db61328dc6855f099415742ab84ca0aaa186c26506190c1e132830686130994184436184ca2c121aec2651ead0d6e0258d8c830b09940c2402184ca0082159c79904b21f1a154c2b305510d06132896c867f09941ad405b80b60d52156c26505590486015812081e703cc15742b184ca0ac2167c0db100d01c642080710e960b3c42442ef87de032a167c7150b1a1b4c37986d90cb209941f782ef067e0b3c3d4433f8e2a1b4c37983ef1b5e16341ae42ef8b1a1c5436986f307de16ec2b086d90cb211643e7833f1ede025c02b84a910620bbc4134071908201c442342cf84a6061c065407186821d2c38a86cd0da635dc379836110921164301858d059e18c43e2831107de24146d7879f0a520154038880d17ba31a44074361864e0d043a587150da61bcc424858d0f9e24141f787a91b5e0d7602a80710a522f744188c69104d0d160488d4b12f5032e2de85bb0a4a15840f280cb04750d06420824f108d0cfe24b808d07de12fa180c26515ed02a661080a885ff099479842ef87360fc46608de91c2d099601180f30602206a0d3c59704c903ce42380f30495027e080809f1c3503ce0798849034e05fc3be426b82fe1c820d3c1a701e621220d3c1a705d609aa0d3c81b05de0bfc0b581a685ff0bfc3a5845906770b3c40342ff85fe0bbc3a587cf0e2a1b3c3338327021a125469d8417026e209c0b480910df90bbe40d849505d60bfc41b8323020205ac65786cf0e120bbc3e74323995e1b3c333874b0f9e02340698146863b07d46158d2718522ee2177c2ef1e250c6e080829b1c7e04aa051c0a300920c6a177c1f505dd016e02d824a8637367416a43178046218a02dc05b108d0c2e20b883685df291c001405b90820bbc02d881b05fe0bd612787ce85df0bbc079884485df008c07982ef05fe207a177c24f0fa503ce01180f310350b6e5768c450822313a16cc4950e150a961a2834315b506e63e18e090ed5069e08086b081e7069c42381b9009620ec709877d1126127469d86650cce328436784c5104e03cc14fce09100d03ce23384b7030217ec5408105128a0a9424489990681039606680e511ea03cc41b424f893a093a134c32b0fc605ac08081671b4a0d4c2478d8704b218fc2cf8bd684b7000c5cf41b985fe1f3c3a5824b04b602341758417106e034c0dc425b904e0fac26280570db219647b7424f998a1b3c33387091931092e025883a849307d418542458e8212d210cc3db0423383441b41dd82720db20b6cacb1f1e2e8a025c04b09020c620a5c139009a3924255410b80462162025c4a1197a12ec18c804b07e623cc2688e0d086a10dc0b78cd30296042c124414b868a0e6c31e892b007a0bfc467410b91e610d466984a107e613440b78e0d073632f417f892b119d012e3a58319009623642508cbd05d6042c7068d7307b6006c1a2816d093a077401e89450c7a18fc76485ed0b122dcc06682850422086409c814b0cca19a470e866109ae219210ccec90f0e1e2c10c831d0eee116c26b84ad05b2197444c842e83bb23646b9801b02da0bfc449877d01ea394424e86730cce34ec3e7416d9c1a100465e888310d230b43ca410b8632012c46c883701a632f41758893088219a4330810b10ca1e2c07a84d682170bac122404b8632128402583010606006c3e784d11ae62ebc07680d1011a280c1d787a302d9012e18c84bb05d6012c43a88730c06042c7068d73080205bc437878b0272009466c81a785fe1f3a085c04b197a219402b831909760bac41b80d302161e2c0b78ec1004a0bfc125410b827203d40ee404b863232f40258e0d080235cc0b784bb0216092417f8893034e1e5c3ef80e31a7e25020d3c1a710810926175814c821721a43ca8883111204e407a810a80970c6441b8cbd09760bac025814d106e034c17582ff0492092e5658a5d1c7a273402b886910ce15ac19f8360849305bc122c8930882199465089410ef9012e0698cbd05d63b040b7804b04220914362866f11b509160698a350d961e3c35d886880970bac17f88930f9e110404686650cd6328432b89410f0e012c7c3422988aa034c1ae814684171154069811683bb115422080d306b9069e44981a705b61c3c37987110cda038c105878a834f1db417a87d8819f07740d380ce814f22ec0f281dd07121464053421980ae1e1a02dc2eb00b508463b987f70d761fe2107c82708be20da105c58b07ce093a0aec4e109c61842058c0b113fd053e3c583e10f0d04661f0885680eb015402c8756803b1edc3974017816e27a4011801700ea007463e884d0162103c1c9401d80ea31fc61f801713d202dc01183af14d202343e38223179e007434186b315f60ea463c407593d230fc0a78aa7016e008c00b811918fa21340588b8b14d205e40bb815d045201d471f8cca823327a40a78aa71a4a2fa400b8d1f1822090464183cf0231053e14f8016816f27a400b80b7187e053c2e185cb04b2172412b8c8318fa31fc1058799041e347c1248c11179e07e4125420f815e2a9a105cc3f002e053c2e48c7f079a27a20a7cc3f016e005c0a7820b1a4a09245ae8b9704b9082e00b8c3f042230445538379029e02dc00b854d1662082c134414f987e) (ReplayFast.packedGroup 6 0x5ac0388101009200441298a47062200bc7a98b7d16a6018c03581d503a20a6c593805d051e07dc6ca804680d7018c026804902d601c40088b7d06223d4c1298101026604ac2308b75106e0c6c149806b1451018e0268049002201c40b583111ea604041298a4716a63d8c24b86b1186620dc65786d90cb2018c02881d105c20272031ccaf0d9e14cc228812b139a03342098063167a090411f8ba1150e1eb473e870d1731018e0e581d3164e2e740fb83810fad011e02387be80230044028806301022102031c07d009a0404024816b1ec60044031802f097224cc26d851f0a4204840978461106e0da40b6404796fa2dc415b8b3c80230134024816b020204cc23088370256033422780711ec600bc03e801116ea1a7434c84e103e6011c0f185131b3d011e0238f51137e125c26086cf0a66104c5ac8b5716be0a4c47f407d809a05ac132835480e30134080804902d63d8c0b3809100e2094c03e8051013a195c3698497098233145fb409d816602e404683ef07d61f5203ec04d02d6239409b807d05d60d3a038c071009901f60268101092e04cc095844f019a353a024c02f009a05ac08084b9009209745cb890901c22df403e87a101450126024802f009a05ac080809d026604ac66484611b2a150c00881ab01a10126017804d02d6040425c80490f42037412e8b9701c32df459e8909037e01f45ce40dd805e01340b58049013b1e84028809c809305ac0808cc90a86012412e8b9716fa028e4e681c917390126080816b1992150c09584bb00920a9c05180d193a61e745ab89911655028e04281ab11420f643b04049825603740708101026610d41e184e309ca2eac0d680491e66367a03ec07d0a85027604088051bf61e9a040c04d02d6040466283ef0db23a840488b2b053a08fc0408b3e80fb270c28a80e680e305ac1a940498202012202ecbef159501260b08917199900be026802f04f204040b5807100ba012441b405d82d60c9c08389c708c239ec5ca81d106a50126026816b1b02123c24b80d9195e1b3c333813b194a011677587ce805f01340b58327005e01145ca816b064e1f92017c04d02d60404193816708ee041c6c0802f138e012402e8dd5025a01f202ec497009a00bc193816b020e271c08082a300e2059c6c08137106e32bc367866700ba0334652814906961bbc129806b811a1f0202ec16b02020c9c0b381071a7a017409e402f89760134080816b00e20c9c0b38d811a7a041c017809d014501160b582fe805f05ac080832702ce09941c480e1025e2464095846705aa24d402281d100d609740178b8480e30c9c0b3810705fe0d4c1a782a3138e0c3412986ee809b0c64038804d007a1d2c09f8945022d0136026874b08b21c54368866101f204fa026c04d026204fc3a580d1064e125c38a86cf0da2199c3308ca51d4e051c068813b19561e62098c849064e1d2c09f804d092e01c406887150d9e199c652826d048a094c08682e90da61bcc36c86590262129c420858d07de16ec177856103161c0431441318e2a1b3c29980d1106e03b40988357028509b638a86d10cc2034465587a8848b1c54367866701a204ec3e7420f95a2189c52041478afa188a0a1c91505262b9a026c84702861d2c03888490e2a1b3c38486670d9a1ae424b87ed01a20be44dd8f13028e3d742b08087094a105c7568827009a20c20a1c8411092211c3a587150d9a35dc09f80d10da2198418a88370b1a105c2578e46827f01c43f6413b85ee30ea08bc7150da2198422c80f99216201a038c071063103de01182fb1039036e13685f68177099426e81930af23ba2038c071017609946fe8846817701c413280bb01b60cac75340db8e96036c03880bb04b20c0205dc07104ca12ec05d832b12760b3c12280f70e2a1b44330813e81ef03dc17d873081ef02dc63a8c110f4219c205dc0bb0e96036e22c80cb8676212205dc8490e961c5436c86590d9a1ae4367807104ca0c9c08687a900aa02ec17d81430f9e095c2bf80cb07fe0c2c29986671ef20cf409840cb904e01b402683eb10620fd44ef40bb8e2a1b6432c87a900aa180c36787090cce116424b82d90c3202ec27987cf04ae2774036837b082e20dc36886610d9e14cc33380d3088204c408b8147027603dc00340bb83ea02347b78323028e0fac066820e80e32104038832b056a02ec06d82f504a60b2c1328187198a1b6432c86d30de61d341f7834501960bd466286d10cc203e2165ccc50da61bcc36c86590656043417485fb05a209b40c3825304ca0f2417784dd0b120b2c3e48cd71699036e05d83ef00e20cac15a83870eca363c3688661102a036c3d54387859e01c205dc07106560bd43a580bb04a60fbc78e8387030e1b4c37986d90cb21b443308265068a032c07cc1870562033440380f90b1e135c4188cc1104d0e1e0c383ef1e3a1b4c37986d90cb209941f780cb0b12190c3e4860f01223ccc4ca8ac681771d2c17a8071065602ea167c32b0ede2d3c3dd40bb87de3c743688661017604fe16787a881770fbc78e86d90cb217ec086876f05a209b408683ef0f52015405d8bdd0896021c04888310f9205a42d0851d0b4604fc2b981f3070d0bd6038832b056a0bd442343c989ce35ec32185590a9a08ca0a0c07702810b8e0da82e2878709944b5410384ca040a0a6c2650299))) (q (ReplayFast.packedGroup 6 0xd0c0aa80e70ed5039608280e481fb0c447a940fb82fa1da207cc01b04ca00ac0818bcb02a638fc67d40e7805609942538073063a06dc20b889681cb0c1404540e38e661db471a87de81c3082462840dd9416072c1e040db852e2e8a068c07f02c9024652a809115b5033e1008bfc819728b410e8920814f0f5c49040a39e5a1f0204fcf8d0ada070a048c0791c7d022e08289730599021625288ae80e3125c0ec402b80560c0c23940639b760f0a02ac52910d100ae031805504a6028c0388905065200ac034807c80570154038806304ca241404f80a3030e094c048802a80e3018c05180d1014601c4031c0850fde015412980a300c6022c042877f00aa094c0518063013e012c053834d0622216c0678836814f027c042874c80c7027c051808500aa094c3f7806300960d540b7877e80c7012c3a1834d0622362433a86610e9a018c5a2409f813e028e04e808580aa094c05180cb010a117406d88d11b720246706818708ba10242598091197a2a440ef80a7056221e40878e3c81b7028c04288d100aa094c025834d0196033e22e8db908ba383420480cf031606244c98153198e12cc65e88f301b5033e02580cf01b9036e14288790592078a067c49f08ba105c14280cf03c9021602a82530146032c0428187009622e41a6817100570ac41568a4b058a0b0c160802b1a61032e05180cb01b601c602a82531c1a061c02580711175037603886d481b7028c06580d180aa061c12988b902e20d0452e869d197a38f2065c0a300aa094c025835502de0d3419980a3010a00f4025805504a60d540b88e0d093e10242598993117600e406283a109210216051804b00aa094c1aa8171010a1fb2060c27b18ce254458040bb933a263420888ea80c301841b9409f80960154129817106a9026615880c70559015602a87a88127012c05140558132028c02a816f0ef90156051809f00aa024a04fc099014605c43a5409381ea024c71986750cee198432b820b04323a6a04cc0990176012c79880bb06f2027c06040bb813e026405d8327002202cc1a740bb813e02ec02480da8177012441e80490176027c068877b0196180c4dc887e8197032c39240d1809220fa065caf30ebd027e04c83290146012c1a740998132012c04f8807019602ec3a5409981320344024880281b702cc4a740d1809202ec5be82dd0e91032e0d082a88183211c424884115e61df205dc481014502e6025835481670bac0a640a3809220ea04fcb9706a90276024883c813301243d2409188ba0262045c04b064e0d42044c05d0049021641b80ed1d0d02064fd89f1082226da03eccbd080215fc25085ae80e30ea4630406b8f361ff429487f6809b0edc0f883b88093001c0358049007a01344a28807082e03fc049882707d62a12035c847109205fc026406381ea174202dc3711639014616f80068093001c2528ddf009a1d2c22c80f50bd1001e0288007106e114424b84c10d9a3284023804d11260122028c83708a2125c26086cd009a109c42440499eda0ad2003c837000e20e44234007800e20dc228849709821b34650804d009238243f04049809a001c41b8451092e1304366842717261fc2003c007009a04e424b883708a2130402482650d9a328404984271c12055c425880906222a042fd8051070a099c75382570c7a397426d81af08fa12342e385c3036e0ef2028c007009a20dc22884970982024c71880fb01fa1b3c33381390116099436c86590976008c42183ef1d3626ac77180510112191434d82fd002d001e41b804d000e114424b84c10d9e199c07181390d9a3284023805b0372018c7428257062202ec25e405b906e114424b84c10d9e013433380e3000e01ac02d8257070a212202dc7d31cba16242cf811b0f95001e41b8451092e130402686cd19420a7c0268049106e01ac424805b108220dc038825308a2125c26086cf0db2196429984bb07de024c74d8ee31c62014407e80fb00fa033407286f10826178430a87a90b7e001a03eca8104ca397400b8f15028a29f202dc837020a0ca406d818100b621040828071092e114426086cf0a66099436c86590d9a1ae465083ef012628bc74d8ee3010e01f409282a71db208ec41888d3018215ca03ec08700a2099415883411996064c0c883690a862454527814508f6104a038c451092e1304367866701c61f3a035c451092e3c6c260406389821b3465084271015016606986730cea199c33084208093013441b8451195e016439a883708a2013465780590e9a20dc657845100b21b34650873f04ca20dc2288caf00b212ec0238175009224dc3a740598da2198436786670d9a328409c80d301ea38cc7af8f78809b011c3be404984d6011e0088318805f0c2400b4011802200bc134804c805f01340b5810100220cac0b387e31e9a211c420824f198a0fbc3e786d90cb2018c0b5810102ce0244132834b013e2e5c23380b900b2209a008c049002200bc026804702d634043f688070f9e0bdc7a983211091018e026816b02021fb40318846808f00bc023845108ae186c41b406390720cbc41b4049802200bc026816b0202008c13280491b822df45c58cbf04b2291c5a980631742170c2e28085173e2e7459e81ff037e0aca031c241048e2cf44508a8680930134017816b02021ac441b8451008f032c4234011809a) (q (ReplayFast.packedGroup 6 0x82c6dc846308ba0b5a057c9e913f618544fb40ad815e27cc05689ac816326cc4d48411135d02be05780b082a3054456a428193c6273c10289dc840728545ac82031635094600f825082cb144c0b2415184f20b8c0a8426f809609ba13dc8fd11f609fc47042718bb61842137c12302f109a6148812c815b02b44d140af815e09a2058c0b1152d09b606c815484d7104441b4187830e084c001412d825a09941964269952e02ac52642678a0a0482074cc3101d2310212ec017040230fa12bc505049d095627a8d1484a714140bf816c84a313bc1be850d1d0507d60fa8eaa82af07d40ab424f83ea342a123c1f5057503460fa80d0848b07d476d40cb83ea032a11dcf190f9d01f603e87ce841f07d4107423983ea0bb211bc1f507c504760fa811c846b07d41ea423383ea0d92118c1f5099106a60fa81a8845f07d42af414183ea0502115c1f50999089e0fa8f16844b07d471f404183ea0102029c1f500a5088e0fa8bfe844307d460041b783ea06da10fc1f517e108760fa8eb6843707d44f0421983ea30e210ac1f51b35084e0fa87a2841b07d41f4420b83ea33ba103c1f5141108060fa88a883e707d46db41eb83ea0cfa0f2c1f51b65077e0fa8e9683b307d479441d383ea24f20e4c1f512e107160fa8d26836307d40d841c383ea1dd20dcc1f5114d06be0fa8cb4835b07d473e41ab83ea237a0d0c1f511b906760fa8ce2810707d40414199845e1f3a0cbc2230f9d06560fa819c8327087c3e7419184561f3a0c5c2150f9d062611087ce830f08943e7418384261f3a0c0c1f5032d05fe0fa819882fb07d412e417b84aa1f3a0b6c57f0f9d05ae11d87ce829308d43e7412f84621f3a090c1f50b0d046e0fa830681b316143e7402b80561f3c20e80d8820f250c4a681f7122101d64f489d903fa269a00dc11b0056338c0838505033200dc20f800b10e2006c3e7883719de016a00ec0750039046e015825d0af6041e00d862281d307fc5f940d9906e01c6038891481232afc11381fd16922adc2088b5080b73b4c02d891480e30b6c104891e80b701c448f405180a2256a00dc265003601cc07480d900e6016c00d826500561f3c08d810711de23b458e809114aa187c65c409180362ebc0488a2b1565046e01587cf04e209bc61c8cb8820f01cc00d8baf16aa0a2c5b240918036024430e802b02820d8447c8d1c812300ac04887ce81d300ac3e785ff057628245a1407381d201cc09740e980e6006c5d7826501b236545e540d98096004441d407380e609940158197032a358406c407384ca00ac15d801b175e01cc0188bca816700ac08d407380560974015826505762d2c02d801b0f9e15ec039857b005630e40db8ae10686006c3e781ab04a1016e00d812100560994059834301d20aec02d8bae81670484132802b003602cc5d78c3900560aec13780e9051102ce00880b280b7041c02d41218242006c1328343020e0364097c291175d036601587cf175e099467181350bfe348420f83b1025e20dc10080d9140d048601587cf04ca052467185ff1a42282420f883702420b6a0a4c01b029200ac3e7821b14a9052600d814881d330e40188e3f1cfa03a403b8f5a820f041c5ca826e82cf2ebc31141658ab2139a02ac055110504f6188813c82c310c421f813282b300ac75541498056052207dc02b0f9e0bec07d40a78056029c3e7402584f200920abcce101c5016e0ab8f4900b5055e55d8abd04fa2aca0aac0930611054610687b2829b254c6e188e2804f13ec01381c506fa3a3c0c1414999721f3a0a3c22119c5050e11081cb0abd04fe1a1802b0f9e04dc09f830e81ff0d0c01580ff0f9d04fe09f81f7062504fe5e781fd146504de09b8bcf146608245ea4137826e081c6404137840a04da09ecf5302772c9c0fb8b52826f080c53940a381460542090c13717f604842088ad8826f080448f41358056193a097c12f026a315c1468c6c826b04bc14c827f18bd04c600d8092825f2c3c57a828115f904b60158baf061902ce7a680b28243246c51f411b84b61f3a08bcb53164e07e4514410f964e2dc41458ba2820b08cc49087ce820700ac693410180561e8a07fc347013d009617b802481fb0df44f640fb800e009207cca39046e1f3a073cc3f17fa07fc62840e5875e360a071c23902f61f3a06fc13502b103765e680dd17aa07fc5d640dd83ee081460e40db8046011c40b40cd9e6e314a051c0a3040a080c51140a3941e08245914073820601cc051800315b62c8c5c6825901f5028e039802b0f46295412c81ea80e700ac1a18ad7054901c60fe8ad908222fd2008c049000e025400880730976028c066817501b603740388b8b05ee1fb2038c311000e0db430080710ef903760248073012a001c25d8011019a05d41a780db80560bac132810316fa3d4c188835301ba036c59340cd809201cc0038be108c20334175801b1cf603f41a981d101150336024800700560ddc5f087ed15de2f8434940a380923864424409580561f3a039c011012a012400384a700e6386401584bb02ea0d545c5825d17e2038c5a9825b03fa07dc2ba8a290abe2c9a04ac00700922f8401584a7012a01cc3f6800715de1a4a039c049003609940158007094e01cc06680f916fa028c3cc40cd8092001c00d826505d600ac6ea8461019a037c73d80e50622) (ReplayFast.packedGroup 6 0x5162068037081203ac0008487087611e4218847f077e046459b80650a6e0e52091c8b303fa2532000c48708f200041df819712c900061bd818b128606440c48199087610f421f843112ba22f427a854902461ba4376868f19ca00041ac41239f060952001c1790812103401680eb11c2000c091818911ed048e2438479077e22ac13681451201000e243847900060efc091826503a505ae243843b08f210c41db83b907220e3c0d88198824722ac480820903fa240c4a188f70a0a1b8c68f888f01562322001c123006611fc00181ad1286141446488f7028608fc4784123823605ac0de8123120105ae0b5800388fe000c48141bd83e2250a0bdc1bd03e205ea0dec12d06c20a820d9c095016e0e6437a41a781360ac43f6413f812a097409f417b9302250c0fb891c82e717f4224852282db050468e406b82da208470a82b1072601aa015c2b10dce00aa0b6c2791b56346c373416b920623b41028900813f027c04a415b846e153458f839b0419007e1c08afb003e3e4a0abc9f513ce07fc4eb40c5818a03aa0a7c2a712c104ee7c58094824f006c10b404f887e10ec206804e824707dc47641198a0a00dc0bf40f5826e084c06e40e9810607646948a30809300141fd80a480570134015404782322b42015c02b0af60cb402487ea805700ac0238127065a025409680f5024602d40748259048e04e663a813903fe07dc5e8413997520814609412380560cb404a812d024604640824123865a03d40158095025a09641a382470cfd03d60158047024e0cb404a812d01f20d7c05ac31f0ee100ae1968095038a00ac19680b5012a0964103812d026d02d6080832c80570cb404a813b03e603d4093812d040e053c0ab819509b6137429c8043001e01e40d981e30056048c09c402b812a01c405a802a82af0cb404a813b029e04b401980e0829f082c005884e82770cb40968095038a029a07ac04702ea03d2070cc3f01c2295a07ac32d012a04ec0f88079008613740ef832d012a04b407a413b865a0254093812d0272082c005807f03a6080c12c85c3045604ec50889fd049a289209dc32d011a025209cc0950146081c12c8b59142a08245b0412f82762e2a023c0470fd5049e026832d00221faa08cc0e71d9a2e92085cad103be2e9207acb8b173e081459340df8b1a16ac64a409b84f21a4a02ac0550f79025e0df836680fb07b404a40698086025202ccba5025d015e516816a809b3b04034815b197a01641b7814f01ea2684026810b062e037c01181a70ea9013603e809b08023834034815b197a016407a89a10096013409c805705e60cc202bc8370ea60bec046805701a60464676407d880201a403e815b197a01641b780f51342012c0b6817b00da07ec057810b01be0f8404b89b0813712842008e0d00d201f40ad8cbd00b20dbc0a780f51342012c2e1812702ae05ec03681fb0135055e1ce8e0d073e012c0f6817309d2055a0b9c39f037a0372093c5c3077a0edc01a812706d1056e66984351b71025e04b810a80fb01f4200805901ea0dbc4d08069197a012c07b81ef0472097a068c943129a07fc4ae406980d203440bd807d9b72053c22e807c81a30164200836f029e03d44d0806902da0f440ad84a1009638342658cbd086207ec04d8d7912ce0f1a04dc0af13e6042c1f080de80d301641b780f513421284200804b00d2026c0d680d1129605cc65e81ad187a0b5c1ce81fb01ee07720fdc0230509077602181fa82e7067412983ba81a3016404d81ad02b601a41b780f51342128420084b302e6132c65e84311c9e30f4068848d01ee012c2508401099610c40da85b10966084407181fb0b92170c1d281dc842332f40da84010b62012c0eb8ceb0776170c4f481dd809602345308a6714c6094452f417380b2026c1b780f5009603dc0d6808d1491026e02c815b01361b1a0a5c0f9043a041204dc4011c1a016404d84010736167407a84a10096052c0b9821d044a00d415f840b1af2176c1558283065905ce1cd84a10802012c70b83b904160d8c6758ed70b860f120a5c39b094210040d68cbd187903d60b78ec080b312842008059073632f414580951b72383421a8cd3125603d209cc02310a103d60d68c3c81bf008c429405986de03d444f80a500b2053c250840106de21dc2018aab07c221b202cc14b06de03d444f80a5094210040b980df085a108c74f88611ba2084409c8aab00b21d920b9c14b01ea12841b787830f1a37442018729034e1e2206fc4a108020dbc213866501be042c09c80951ba208440468f790eb5037e192859701be18ca0a5c36f01ea0cd419b40f5829e1284200804b1c1a132c65e846502e6032441b8499029603d43c380d305f6077207ac0c9014a015c146878b011a0bec07a8228851b0f8417d8aa282971d9c3ac875702961c9a0b9c4a10802132c2328ec1012a05ca0a7c0231b7211943a5814f012a0c620a7cdb908ca1284201844708020dbc025814f10a2215c430805707c2023417d8a61047227920a7c4a10806111c200836f0096084446c80a50192126c069828d05f607740a78aa2851b20a441986bb0efd0a2e6dc846502e63b02027c04f00290a26653821c8073012c3738dab01da031c01c428586d60ce2047c911129a08144ae404d89421004041804d050a01e401a808e850b020c2508401077a)))) (q (q (ReplayFast.packedGroup 6 0x254007843711e617e40268b19038a12842678d830752120407285fb0bea10f446c804b096e0d6c45d8837004614140298efd068e016c5358f40804702541e1809b0ffe0bec05a80bc802f005c00785fb0bea10f421b88d9012a012c25b83c30136029c05a802300a312840744023812a012c09c83471161005e00784370942133c21e8095009612dc0748017068e18dc07c8ca70295005e04a84a1096e003c21e80e911b210dc479804d0bf2012c1a6817d002e155c0a08044802f3bf431f818f0079003e00784dd00fa025400b8023075a0ad431e803d00761404283818f0096013465e851104720074027c0af00aa055a01dc09500960372011c00f00460d1c00b84dd00fa02ca017caad154a07fc5474023802e012c00784dd00fa137c04a84b7069a0d5408280f901a20ca40b8821d0a0e086413b835b1176008c250803d194d005e04a81c5001e2a4465e804d090213f42828503012a012c00b8059147606dc10c83af02c601aa00bc00f0a0a2a44250848111b2005c04a84b704320e9c0bd814110421244158803c802f1284026800f0b02141426e84db012a005c1a386410b520fcc0ad40178096027a007c04d012a012c00b84a3119a372c0e28311001e0d1c71383af145202547a981fd16a5003e00b84a30096233465e86511b6202540e28e190bb2181c46c84b7001e00bc10e8ba4805f0914083816c801f025400781e91c46078c00d810712fa016200bc095009612dc0178017069a0d54194817100762cd431c80f901a2052c2508ca68077012c31d823108fa183401e80f90296086413b8061004729ac0794017812a00bc2508023002e190401d83470286223423584ce802f02540118201197a12842408017005e236402580510c1a18e46bd804f0b461474686821d00ba018622e8e0d0756366202ec09519d620dc53580c9016213543a5805d14f6044c54f405d8e9607fc55c40518046025400084a1002e00bc02584b70c7a0d1c04a82890275013e04a802f002e012c022c08d148500ee65e86410c760d1c2888d7319d5008e00b8095005e012c01180e2805f0484127860f0c75008e65e84a10902005c04a804b00460d1c26883af01b9008e04a863d0c8218346bd84430a3a05f411c81e0802f025459a8230802b02b426380d68003102400088368007044c39140018046000c1cc8409081a00dc00a8017087a10fc0cb81c9054e04640e582d303ae06d4116839908120004675848b0912102c21d8a51022200bc2918cb3007603dc1a3848111ca18ec0288986807725dc44e8979125200fc00f402f832e08b424484790a9a170c3128266802f058407540158006065c08c8015045a250c0cc8980802b072c0eb8197087610f400a8b36800710242068003002e008e204800119d602ea00bc037054e03c2001c48708f210240008ceb077e000c1b089970312008c4a181ff1301000e0118943111a10240008ceb005e2d8c001898b12de23a44c788a30702044c3a340038312005c0ff8002805f062415781aa804706240198ce900f21c0c0d084dd0402013a00bc04b06ba061c5b1834902f1000e204800119d611a2000c00312ca00040ce8095090e11e40a3814c8007000c0008409087610c44b2875d03ae07541cb83ff07fa008c00b8b2f132d008e13281f30325005659a85228007000401d8409090e102c206843f08f2000c0258265025a07cc04a819104da0ef41c5827501e2332c0bc827a80070054030804500ca122423c862900460004283843b087a10fc21881f3033a0a9c02e894301a208040e58b2d072e0b5400183ff07fa04fc017405d80020674283848708f211fc1de83ff07fa03bc23f843d087e072c16a805f027e0d1c02e40658812000421d84310eba2592022c061002a1024000840b087610c41c6814f1ada048c3ae80650876102421880010eba06740228537166d048e0008b3908fe000459c888d08620054205806108120e340a78d6d01a2019604a8949112a0bc2030cec7002901164a180d10766048a00ac0010912102421d843d087e11e42188015008a0674030875d039618a44b7896905a60514497406180020054022819d036a07cc13c837b12c6251c4ae85d70766048c4a18b370a1614dc4ac84ed0a6233f42f3404589120114423401592ea122423c85610c520004283843d087e05ac0f9819d002a049c10081cb165a0b4c03082091301018645b814511590056000819d0ac200ec283840b081a10f421880d100ca22cc1d5807912ae00540d280610a7a073c0b289230b6a257a0b5c5610047008c04a848908f218a440e414d847609820a2c2b71029049e28081ea81df22cc032c94d04122572001c1ff03fa2302000c409081a10ec21880010006049c019824703be14041ca81ab00ca03bc0a68836824f000c0008487087611e421883bf03a600b41ca81e512c9000e000816b07fa0ffc243843b08f210c41328145077e14140938395073206a409180651286154c03e8002824f09940c581d704c6049c0d98943033307f4462418b8a0a048c4a18b370aa614dc111414582d60ebc0a28265091211e431489810812265c4ce80bb0c2a21f20a2c265000205ac1ff8409081a10ec218803701d605140c583af01a222341ca806502f9062e0a28943054e00041328487087611e421883bf024614141cc81eb0729) (q (ReplayFast.packedGroup 6 0xe6003803900ae017c5684039800e015c2bd80dc804b0e6c7884011800e00e4008805701ba15ec02f40118fda001c02b8059095200940088eef1b55018600380dd00ad0106020894280b3016415a803900ae0d1c09e40398072015a02cc05700b200e202ec0070de901660038d7500be015e00380d90c45008e0e0801e802702540da81d70396015c02c8095002608245378a71134e28dc01f80231452025c1a38a6c80af02540e2800700ea305c5ed80650095015653781fd182d012e60d81fd14e1012602682168083001c48e81f7130100ee0038bd318fa07dc60c4039800e2b4200ec481197a007201ac0071d6100b600380e68057020c03f81af009100a600380dc8033001c09b401780ce0472009c9f7192e32740328bec800f001c0988007009603440bb40078026001c0968265002e025412d811703922df45d182991595005e0aa80071452005c4e6811b003202ac54340198c2600640c98b66803309b45cf8017139a004c5a98007145200ac593801917421924376855d1eaa06d478a8d128033090459e8d25173a071c2d98566800f001c00c811b0321006603e811b000f04c404a8007002e099400c81f3043a02140954019812a08640038017025a0994014822508da01ec03b8461094a39ec099844504e60a42003c2650032025410c8d1900f208cc0034029812a004c096826504b63b345e54019802609940258179003200a40c88ecd04b500a65e5812c8033012c0bc812d04ca054c68d82250322043a00bc017005209bc00c80bf025900a609682a100330d74617835d18aa04b414c826500323b341ae8191002e04b45788e590492031c7c48621015d0066014801906ba295a00cc02914b604b41328a33052a09f45068a59018e30945144017805204b400c8a5b002e28cc14b8a74802f006404a835d005a005a00cc095025a099400c835d03be07cc26f821d0432021413a806a803300d4009809500320d2412d4035876a0ecc09682a101360a4200cc01300322ff2015c013185600d2014c02b012a00a409682a104de02fa015c029025a00e401582a103f209bc5934039810e00a40098c2b00720744096826501fe0d2415082911b2a031c0458bf8807306ec0398092806b09b40a4402b80262eb40968c1f052e301a014c2650056066c016808706ba005c04a803504de30bc0a881290052107462a826b15e100d61ae8b668057021c1ae802d002e0254009812d185e00ac5a9826f15c60a6460f402b86ba021c0e6802d002e2f9411f8a9d047a310c0158b66802f09940e9801680570254025815e805304b464d82991611006665d8bb8802f004c62880cf14ad004e009818300f900360068c4a8027046c00b81ed146213940098374802f099409a8268801b31442d98c5280172c4458985b3161900260048017001600346b985d901da003c25d80888017002c0b34017801235cc005800f01b5002e04a82f700ba0254025800b044e333a005c04b0012002c25084d1075212046b980188017012c00480950146002402e809503be003401d800b0e06025402e81df00961394349400d875e2f7a005c0b9001305c4004849f08ba013400b8e41001a0ea420c815300160254020804b04161bd200bc0950012010402e804b001600a4006c009012a010406b800b801205c404a821900c100260b8816f00ba003c04a883701da00240f98195009a24ac006800b117e2bfc02b400d801205c4076813500ba0254025810b03020d1c0ca81df001e0134420800d03e605bc163848303b609d406083f31002005c06f400b801e017404a81df049e1b042d54009812a003c0b8804b00ba20dc07680090056002c02a803919a2106c01a83c5117e015e07d80a8807302540b8804b00ba20dc076802b0072002c02a8cbd047203741d98cdb0101015609b802980aa048200bc0b50bfa0422005c04b02e203b416381a6801305c4076816f012a012c00b80cb00ae002401480350502381c65e80a10016336c0cf825e8017025402580570942032c006800b020a023c0b784b3074603542ad8d9281ab012c02b81590209005e04a804b002e32f4250809500962b4404a81f105ae082a061c5530241017604a805d00820354061817101d9030e04a805d0082035401b804b17660d5406181ab01da119409940d581c6003c02688410096017428286230a0202540f9804109ba136c70384810b4a327c41b80db05ca035456140e3801e0134420804b00ba14143118501012a07cc02084dd09b605c441b80f11c0e32f42d2823901c503c604a805d008220dc0b8800f009a210402585050c4614040f984dd09b601c40d58e07197a1694071cc9f0102336c17285e308a501762408039001e0174548858101b703ec3ff405d89ba0254025805d012a035e025813681a3012c06d40bd817a27cc6438381191902f605e89eb0706322205ec37f01f902ee4e48b690412272a059c2fb012902c61e5822e815f0a9c6aa40ad8dfe33aa053ca9b152a104453c408582a602145ba406589de019204fc0010511026e1328115115e346a03ec15500f209b40968265052225842ed8de280f30a84096406b95f22b9414c827f1845001e003824a80cb0e0436440619a32301202ec1f501b9016e019821d035a0a1a02ccc6f0412296a02ac5530de9008e3568688802f0ebc520400f802e) (ReplayFast.packedGroup 5 0x128447983f30736117461e40218006025401d8011001e0104420816f012a002c1e28021004600f40598c21011a2802011c89f01660182010c011078a015c0b98011008205bc0078ed101922aa2005c2570b562eac15e8cb2800700e40008011008205bc0b8800f001212cc04a8101035a08640a084a1013e007c7b0870101d6000c1d780e5004a0162001c011008200247b08837197a003c420816f02e202541e385ab0016008c01089f900062ac2010c84101a61c8c01785b3155d007e00884a1001e2104259809500a600840ae8509078a227c6108ab08027072c0da80950026079c0fe806300aa012c51b8a5b141a00fc089801e800f001c05d402f800e00ba027c007009d019e003809080cb001c0384063800e01d2030c00709a9011e0038ba4808b001c07c4041800e0d3a01ec007154d00d60038354804f001c0774023800e3a42010c095016600d2008c0070022025401080e704260382010c011004e008401e8061000e009c0088095004200ec0198023044100f60038095007600cc0d680b7154e30440ea81b7016201ba01dc007008900860038027026a008404a8001037203a40c7825904ba02cc254809c804f001c00880f50129004604a81c5000e009c01d8981130602dc13c8095008e06cc08e8399076a004403b8ca70a9e00f41388daa80770bdc04a40278082018c0818061000e025405b8983130206cc08e839907660ebc1da8077179e31e401d854f18ce009c63f85c90429018e0038041187e0186059809c8083001c03080950b0215c42bd81c5174a0ebc1d38007012a2e94254820f00ae006c62480630082033442040418036025428e81e30436010401285aa80c7138c29d85170a260f4c1ee406180461fb2018c095038a00c2011c007012a12a410f802280af001c25487010c4901060038eb48073001c1a640238062006c12c81d50396075c01c83470046305400d81b5066a09e46038c1b17b6276428782b9007e01040d14023800e025400d818f04ba06340fe81ff00460254121823d151606b451b402393de32445f58c9314da00fc1d783b3072602f46458023047e208c563882480831a2c32d82e68073001c018801b04b202540c7825d0396063459e8b5303fa08fc51481ad150d00c60038031025e015a018c00700ae1bd400380110952018c02b803900c215ec0088f8100ca00c40c2804102d90196003832715ee043465982e902f900c60088f810072015c0308065076616040c284a90912123c04c82b1090600c403388211b3210e40d68175064e05a2033c0070bfa047c0928d3715a20d1c16a40658bb23d8402fc21910420ac202cc5ab176d))) (q (ReplayFast.packedGroup 4 0x40ce801b000e00440b8800510e2070c23f821d002e01ec25083b707fa0074027400580220254000819d117620dc002800b033a011408c89da800b000c0088171012a00040ce88bb000e006c024817d106e02540ce8065006e29ac0bf84dd0009002e04a800102fa001e0268010800b01a40224003800a000c04a8001033a32dc08c8011012a22ec0338836800b025400081b88007000404a822f09ba056400184810021000e04a8001038621c400d8011003a32f4026806d009d00060088001000a00cc00380950012063c01a817102de06b410e8021197a0134535883704720da4001800b078a029c3918af11226044c0404003812a0014000847f005900060088009031e00340018347000a12cc12c8001006602540d6821d00ee1284267809f0872016c00f40058022000c0028347001a096404a8d7303ae07540568001096612840748009031a00ec0c7805309020c447a980c500250036004818f00060d1c0e5825903ae001c6ff8e2700ae0fcc02c4005800e00440028095038a011a003c00f0021001604a80450106009c25980e9006a131c0b78015108208d400681cf000e01fc0024015808a174c01581b1002900865e288ba8007025400884b3001200e40c7818d0002075c0ea8259039601440018011008205bc01080a5124e) (q (ReplayFast.packedGroup 1 0x1204026800b000a154c061804305622a44535400b800200c2003c01100020ebc04a80090902383402f40058002017404a4003812a0064000c003012a) (ReplayFast.packedGroup 0 0x319000a000404a8029012a084c00180058002025400380110012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21352 : (runProg 6 (evenMask 217) (s21352,get4 s21352 0) p21352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h60 h64 h72 h78 h87 h92 h93 h102 h122 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4541 u29 29) u60 60) u93 93) u124 124)
  have u81 := (R (R (R (R Z4542 u29 29) u60 60) u93 93) u124 124)
  have u33 := (R (R (R (R Z4543 u29 29) u60 60) u93 93) u124 124)
  have u97 := (R (R (R (R Z4544 u29 29) u60 60) u93 93) u124 124)
  have u14 := (R (R (R (R (R Z5145 u29 29) u60 60) u78 78) u93 93) u124 124)
  have good : Claims4 f s21352 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5651 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,Z6898,Z1105,Z1105⟩,⟨(R u102 Z2089 102),(R Z7586 u122 122),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z3105⟩,⟨⟨(R u65 Z237 65),(R (R Z5867 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,(R Z7054 u16 16),Z1311,Z1311⟩,⟨(R u109 Z2319 109),(R (R Z7793 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3493⟩,⟨⟨(R u107 Z545 107),(R Z6258 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1558,(R (R (R Z7256 u64 64) u92 92) u128 128),Z1558,Z1558⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨(R Z906 u17 17),(R (R Z6598 u64 64) u128 128),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1853,(R Z7363 u16 16),Z1853,Z1853⟩,(R u102 Z2777 102),(R (R Z5267 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5718 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z6927 u16 16),Z1133,Z1133⟩,⟨(R u43 Z2212 43),(R (R Z7633 u24 24) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z348 u72 72),Z6012,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1327,Z7137,Z1327,Z1327⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7851 u64 64) u122 122) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3615⟩,⟨⟨Z593,Z6352,Z593,Z593⟩,⟨(R u23 Z1590 23),(R Z7298 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2617 113),(R (R Z4926 u29 29) u93 93)⟩,⟨⟨(R u23 Z941 23),(R Z6715 u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u102 Z1970 102),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2827,(R (R Z5363 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5747 u29 29) u60 60) u93 93) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1161 23),Z6967,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2235 107),(R Z7663 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u1 Z423 1),Z6086,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1397,(R Z7182 u16 16),Z1397,Z1397⟩,(R (R Z2458 u16 16) u64 64),Z3710⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6440,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z7321 u16 16),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R Z2676 u124 124),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨Z999,(R Z6768 u16 16),Z999,Z999⟩,⟨(R u102 Z1995 102),(R Z7444 u92 92),(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2869,(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨Z177,(R (R Z5786 u60 60) u124 124),Z177,Z177⟩,⟨(R (R Z1252 u72 72) u87 87),Z7003,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2272 107),(R (R (R Z7732 u64 64) u122 122) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3434⟩,⟨⟨Z499,(R Z6170 u16 16),Z499,Z499⟩,⟨Z1425,(R Z7225 u122 122),Z1425,Z1425⟩,(R u113 Z2511 113),Z3793⟩,⟨⟨Z772,(R Z6484 u24 24),Z772,Z772⟩,⟨(R u102 Z1769 102),(R (R Z7339 u16 16) u24 24),(R u102 Z1769 102),(R u102 Z1769 102)⟩,Z2734,(R (R Z5048 u60 60) u124 124)⟩,⟨⟨(R Z1039 u92 92),(R Z6824 u24 24),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2056 8),(R Z7507 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2963,(R (R Z5587 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5661 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,(R Z6907 u92 92),Z1115,Z1115⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7597,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R Z5872 u60 60) u124 124),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1315,Z7086,Z1315,Z1315⟩,⟨(R u109 Z2323 109),Z7798,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩,⟨⟨(R u107 Z554 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z7277 u64 64) u128 128),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R Z2574 u122 122),Z3874⟩,⟨⟨Z921,(R (R Z6628 u64 64) u128 128),Z921,Z921⟩,⟨Z1875,(R (R Z7368 u16 16) u122 122),Z1875,Z1875⟩,Z2787,Z5283⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5723 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1137,Z1137⟩,⟨(R u43 Z2222 43),(R (R Z7647 u24 24) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3209 u122 122)⟩,⟨⟨(R Z352 u87 87),Z6032,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1350,(R (R Z7151 u64 64) u128 128),Z1350,Z1350⟩,(R u109 (R u102 Z2363 102) 109),Z3620⟩,⟨⟨Z609,Z6366,Z609,Z609⟩,⟨Z1605,(R Z7307 u16 16),Z1605,Z1605⟩,Z2647,Z4935⟩,⟨⟨Z982,Z6731,Z982,Z982⟩,⟨(R u102 Z1981 102),Z7415,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2836 u87 87),(R (R (R (R Z5370 u29 29) u60 60) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5751 u29 29) u60 60) u93 93) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1165 23),(R Z6973 u24 24),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2239 107),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3327⟩,⟨⟨(R u65 Z443 65),(R Z6106 u16 16),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1403,(R (R Z7186 u16 16) u122 122),Z1403,Z1403⟩,Z2479,Z3737⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z6454 u24 24) u92 92),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1665,(R Z7325 u16 16),Z1665,Z1665⟩,(R u49 Z2688 49),(R (R Z5007 u29 29) u93 93)⟩,⟨⟨Z1009,(R Z6774 u16 16),Z1009,Z1009⟩,⟨Z2021,Z7455,Z2021,Z2021⟩,Z2879,(R (R Z5455 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5814 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z7008 u64 64) u128 128),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨(R Z506 u78 78),Z6218,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1437 u60 60),(R Z7229 u24 24),(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2522,Z3810⟩,⟨⟨Z776,Z6518,Z776,Z776⟩,⟨(R Z1781 u97 97),(R (R Z7343 u16 16) u92 92),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R Z2757 u38 38),(R (R Z5197 u29 29) u93 93)⟩,⟨⟨(R (R Z1067 u17 17) u29 29),(R (R Z6855 u64 64) u128 128),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z2066,(R (R Z7538 u64 64) u128 128),Z2066,Z2066⟩,(R Z2970 u60 60),(R (R Z5601 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z6918 u16 16),Z1125,Z1125⟩,⟨Z2175,(R (R Z7604 u64 64) u128 128),Z2175,Z2175⟩,(R Z3153 u93 93)⟩,⟨⟨Z300,Z5972,Z300,Z300⟩,⟨Z1319,(R (R Z7108 u24 24) u92 92),Z1319,Z1319⟩,⟨(R u109 Z2328 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3540⟩,⟨⟨Z565,(R Z6302 u24 24),Z565,Z565⟩,⟨Z1572,(R (R Z7289 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z926,Z6676,Z926,Z926⟩,⟨Z1885,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1885,Z1885⟩,(R u23 Z2802 23),(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5735 u29 29) u60 60) u93 93) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,Z6942,Z1142,Z1142⟩,⟨(R u107 Z2226 107),(R Z7652 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u8 Z366 8),Z6052,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z7171 u64 64) u128 128),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u45 (R u43 Z2395 43) 45),Z3637⟩,⟨⟨(R Z615 u92 92),Z6392,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7311 u16 16),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R Z2652 u60 60),(R (R Z4955 u29 29) u93 93)⟩,⟨⟨(R Z986 u81 81),Z6742,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u102 Z1986 102),(R (R Z7424 u24 24) u92 92),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2840,Z5378⟩⟩,⟨⟨⟨Z141,(R (R Z5758 u60 60) u124 124),Z141,Z141⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z6978 u24 24),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u43 Z2243 43),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3359⟩,⟨⟨(R u14 Z471 14),Z6120,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1409 u92 92),(R Z7192 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2485 u128 128),Z3760⟩,⟨⟨Z724,(R Z6464 u24 24),Z724,Z724⟩,⟨(R Z1675 u128 128),(R (R Z7330 u16 16) u122 122),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2713 113),Z5012⟩,⟨⟨Z1021,Z6784,Z1021,Z1021⟩,⟨Z2041,Z7464,Z2041,Z2041⟩,(R Z2890 u128 128),(R (R Z5462 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z7030 u64 64) u128 128),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u45 Z2310 45),(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩,⟨⟨(R Z510 u78 78),(R Z6238 u16 16),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u14 Z1533 14),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u49 Z2526 49),Z3823⟩,⟨⟨Z822,(R Z6556 u92 92),Z822,Z822⟩,⟨(R u107 Z1818 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u102 Z2768 102),(R (R Z5236 u29 29) u93 93)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R Z6868 u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u102 Z2076 102),(R Z7569 u24 24),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u43 Z3016 43),(R (R Z5607 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5713 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z6922 u16 16) u92 92),Z1129,Z1129⟩,⟨Z2203,(R (R Z7622 u64 64) u128 128),Z2203,Z2203⟩,(R Z3182 u64 64)⟩,⟨⟨(R u23 Z320 23),(R Z5989 u92 92),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1323,(R Z7114 u24 24),Z1323,Z1323⟩,⟨(R u45 Z2335 45),(R (R Z7831 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3585⟩,⟨⟨(R Z588 u16 16),Z6332,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1580 23),(R Z7294 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2605 113),Z3884⟩,⟨⟨(R Z932 u81 81),(R (R Z6700 u64 64) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1889,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1889,Z1889⟩,Z2815,(R (R Z5316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5743 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z6959 u24 24),Z1146,Z1146⟩,⟨(R u107 Z2230 107),(R Z7656 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3252⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z6064 u92 92),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1365,(R (R Z7176 u16 16) u24 24),Z1365,Z1365⟩,(R u109 (R u107 Z2421 107) 109),Z3680⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6416,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z7316 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,Z2667,Z4984⟩,⟨⟨Z992,(R Z6764 u16 16),Z992,Z992⟩,⟨(R u102 Z1991 102),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2852,Z5388⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5772,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1245,(R (R Z6991 u64 64) u128 128),Z1245,Z1245⟩,⟨(R u43 Z2249 43),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3399⟩,⟨⟨(R u14 Z478 14),Z6140,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1416,(R Z7215 u24 24),Z1416,Z1416⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3764⟩,⟨⟨(R Z749 u16 16),(R Z6474 u24 24),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1754 u33 33) u38 38),(R (R Z7334 u16 16) u24 24),(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,(R u113 Z2720 113),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨Z1031,(R (R Z6817 u64 64) u128 128),Z1031,Z1031⟩,⟨Z2048,Z7492,Z2048,Z2048⟩,(R u113 Z2934 113),(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5854 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z7041 u24 24),Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩,⟨⟨(R u43 Z522 43),(R (R Z6248 u16 16) u24 24),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u14 Z1538 14),(R (R Z7247 u64 64) u128 128),(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u49 Z2530 49),Z3843⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z6582,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1833 u97 97),(R (R Z7357 u16 16) u92 92),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2773,(R (R Z5258 u29 29) u93 93)⟩,⟨⟨Z1101,(R (R Z6882 u64 64) u128 128),Z1101,Z1101⟩,⟨Z2081,(R Z7574 u24 24),Z2081,Z2081⟩,(R u107 Z3042 107),(R (R Z5635 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5658 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R Z6901 u16 16),Z1112,Z1112⟩,⟨Z2092,(R Z7588 u92 92),Z2092,Z2092⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z239 65),(R (R Z5869 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1312,(R (R Z7056 u16 16) u24 24),Z1312,Z1312⟩,⟨(R u109 Z2320 109),(R (R Z7795 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨(R u107 Z547 107),(R Z6278 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1560,Z7261,Z1560,Z1560⟩,(R u113 Z2554 113),Z3866⟩,⟨⟨(R Z907 u17 17),(R (R Z6600 u64 64) u128 128),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1856,(R Z7364 u16 16),Z1856,Z1856⟩,(R u102 Z2779 102),Z5275⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5720 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R Z6928 u16 16),Z1134,Z1134⟩,⟨(R u43 Z2213 43),(R (R Z7641 u24 24) u122 122),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6014,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1338,Z7139,Z1338,Z1338⟩,⟨(R u109 Z2358 109),(R (R (R Z7852 u64 64) u122 122) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3616⟩,⟨⟨Z602,(R Z6354 u24 24),Z602,Z602⟩,⟨Z1591,(R Z7303 u16 16),Z1591,Z1591⟩,Z2626,Z4930⟩,⟨⟨(R Z960 u17 17),(R Z6719 u24 24),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u102 Z1973 102),(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2830,(R (R Z5366 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5748 u29 29) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1162 23),(R (R Z6970 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2236 107),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3263⟩,⟨⟨(R u65 Z434 65),Z6092,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R Z7183 u16 16),Z1398,Z1398⟩,(R (R Z2459 u16 16) u64 64),Z3712⟩,⟨⟨(R u14 Z679 14),(R (R Z6446 u64 64) u128 128),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1653,(R (R Z7322 u16 16) u92 92),Z1653,Z1653⟩,(R Z2679 u124 124),Z5000⟩,⟨⟨Z1003,(R (R Z6769 u16 16) u92 92),Z1003,Z1003⟩,⟨Z2017,(R (R Z7451 u92 92) u122 122),Z2017,Z2017⟩,Z2870,(R (R Z5443 u29 29) u93 93)⟩⟩,⟨⟨⟨Z181,Z5788,Z181,Z181⟩,⟨(R Z1253 u72 72),Z7004,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2273 107),(R Z7737 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3439⟩,⟨⟨Z500,(R Z6186 u24 24),Z500,Z500⟩,⟨Z1427,(R (R Z7226 u64 64) u128 128),Z1427,Z1427⟩,(R u113 Z2512 113),Z3794⟩,⟨⟨Z773,(R (R Z6486 u24 24) u122 122),Z773,Z773⟩,⟨(R u102 Z1770 102),(R (R Z7340 u16 16) u24 24),(R u102 Z1770 102),(R u102 Z1770 102)⟩,Z2736,(R (R Z5051 u60 60) u124 124)⟩,⟨⟨(R Z1040 u92 92),(R Z6825 u24 24),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2057,(R Z7508 u24 24),Z2057,Z2057⟩,Z2965,Z5589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5662 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R Z6915 u122 122),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7598,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z5956,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1316,(R (R Z7094 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R (R Z7802 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3503⟩,⟨⟨(R u107 Z556 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z7282 u64 64) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,Z2575,Z3875⟩,⟨⟨Z922,Z6638,Z922,Z922⟩,⟨Z1876,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1876,Z1876⟩,Z2795,(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5724 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,Z6933,Z1138,Z1138⟩,⟨(R u43 Z2223 43),(R (R Z7648 u24 24) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u8 Z354 8),(R Z6038 u16 16),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1354 u92 92),(R (R Z7162 u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3632⟩,⟨⟨(R Z612 u92 92),Z6372,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1608,(R (R Z7308 u16 16) u24 24),Z1608,Z1608⟩,(R Z2649 u60 60),Z4939⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z6732 u16 16),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u102 Z1982 102),Z7419,(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R Z2837 u87 87),(R (R Z5371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5752 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1166 23),(R Z6975 u24 24),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2240 107),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3328⟩,⟨⟨Z455,(R Z6108 u16 16),Z455,Z455⟩,⟨Z1404,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1404,Z1404⟩,(R Z2482 u128 128),Z3756⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z6456 u24 24) u92 92),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R Z1672 u92 92),(R Z7326 u16 16),(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R u49 Z2693 49),(R (R (R (R Z5009 u29 29) u60 60) u93 93) u124 124)⟩,⟨⟨Z1016,(R (R Z6777 u16 16) u122 122),Z1016,Z1016⟩,⟨Z2022,Z7457,Z2022,Z2022⟩,Z2882,(R (R Z5457 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5815 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1283,Z7012,Z1283,Z1283⟩,⟨(R u45 Z2300 45),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨(R Z507 u78 78),(R (R Z6230 u64 64) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1519,(R Z7233 u24 24),Z1519,Z1519⟩,(R u49 Z2523 49),Z3811⟩,⟨⟨Z809,(R Z6540 u92 92),Z809,Z809⟩,⟨(R u43 Z1789 43),(R Z7344 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2759 u38 38),(R (R Z5211 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z6856,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨(R u8 Z2067 8),(R (R Z7545 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2972 u60 60),(R (R Z5603 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5699 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R Z6919 u16 16),Z1126,Z1126⟩,⟨Z2177,Z7608,Z2177,Z2177⟩,Z3158⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z5980,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1320,(R Z7109 u24 24),Z1320,Z1320⟩,⟨(R u45 Z2330 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3553⟩,⟨⟨Z579,(R Z6304 u24 24),Z579,Z579⟩,⟨(R u23 Z1577 23),(R (R Z7291 u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨Z927,Z6680,Z927,Z927⟩,⟨Z1886,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1886,Z1886⟩,(R u23 Z2803 23),(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5736 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R (R Z6945 u64 64) u128 128),Z1143,Z1143⟩,⟨(R u107 Z2227 107),(R Z7653 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z6054 u24 24),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1360,(R Z7173 u16 16),Z1360,Z1360⟩,(R u109 (R u107 Z2409 107) 109),Z3639⟩,⟨⟨(R Z616 u92 92),(R (R Z6400 u64 64) u128 128),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z7312 u16 16),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R Z2653 u60 60),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z6746 u122 122),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u102 Z1988 102),(R Z7425 u24 24),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2841,(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5759,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1238,(R Z6979 u24 24),Z1238,Z1238⟩,⟨(R u43 Z2244 43),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3392⟩,⟨⟨(R u14 Z472 14),(R Z6122 u24 24),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1410 u92 92),Z7193,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2486 u128 128),Z3761⟩,⟨⟨(R Z746 u16 16),(R Z6466 u24 24),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2714 113),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨Z1022,(R Z6794 u24 24),Z1022,Z1022⟩,⟨Z2043,(R (R Z7478 u64 64) u128 128),Z2043,Z2043⟩,(R Z2892 u128 128),(R (R Z5463 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5850 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1304 u81 81),(R (R Z7033 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2311 45),Z7772,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩,⟨⟨(R Z511 u78 78),(R Z6240 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1534,Z7239,Z1534,Z1534⟩,(R u49 Z2527 49),Z3829⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z6560 u92 92),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z7353 u16 16) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u102 Z2770 102),(R (R Z5244 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z6873 u64 64) u128 128),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨(R u102 Z2077 102),(R Z7570 u24 24),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u43 Z3018 43),(R (R Z5614 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5714 u29 29) u60 60) u93 93) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1130,(R Z6923 u16 16),Z1130,Z1130⟩,⟨(R Z2204 u122 122),(R (R Z7626 u64 64) u128 128),(R Z2204 u122 122),(R Z2204 u122 122)⟩,Z3183⟩,⟨⟨Z341,(R Z5992 u92 92),Z341,Z341⟩,⟨Z1324,(R (R Z7116 u24 24) u122 122),Z1324,Z1324⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7832 u64 64) u122 122) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3598⟩,⟨⟨(R Z590 u16 16),Z6340,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1581 23),(R (R Z7295 u16 16) u24 24),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2613 113),Z3885⟩,⟨⟨(R Z933 u81 81),(R (R Z6708 u64 64) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7390 u16 16) u122 122),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2818,(R (R Z5349 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5744 u29 29) u60 60) u93 93) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,Z6962,Z1147,Z1147⟩,⟨(R u107 Z2232 107),(R Z7657 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z6070,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1371,(R Z7177 u16 16),Z1371,Z1371⟩,Z2435,Z3683⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z6420,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7318 u16 16) u122 122),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2670,Z4987⟩,⟨⟨Z993,(R Z6765 u16 16),Z993,Z993⟩,⟨(R u102 Z1992 102),Z7435,(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,Z5773,Z165,Z165⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2251 43),(R Z7703 u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩,⟨⟨Z483,Z6152,Z483,Z483⟩,⟨Z1419,Z7216,Z1419,Z1419⟩,(R u113 Z2506 113),Z3765⟩,⟨⟨Z752,(R Z6476 u24 24),Z752,Z752⟩,⟨(R Z1755 u33 33),(R (R Z7335 u16 16) u24 24),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2725 113),Z5040⟩,⟨⟨Z1034,(R (R Z6819 u24 24) u92 92),Z1034,Z1034⟩,⟨Z2049,(R (R Z7500 u64 64) u128 128),Z2049,Z2049⟩,(R u113 Z2937 113),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5857 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,Z7049,Z1308,Z1308⟩,⟨(R u109 Z2315 109),Z7783,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3467⟩,⟨⟨(R u43 Z525 43),(R Z6250 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u14 Z1539 14),(R Z7248 u92 92),(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u49 Z2532 49),Z3847⟩,⟨⟨Z883,Z6588,Z883,Z883⟩,⟨Z1837,(R (R (R Z7360 u16 16) u92 92) u122 122),Z1837,Z1837⟩,(R u102 Z2774 102),(R (R Z5263 u29 29) u93 93)⟩,⟨⟨Z1102,(R (R (R Z6883 u64 64) u122 122) u128 128),Z1102,Z1102⟩,⟨Z2083,(R (R Z7576 u24 24) u122 122),Z2083,Z2083⟩,(R u107 Z3044 107),(R (R Z5640 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5659 u29 29) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,(R Z6905 u24 24),Z1113,Z1113⟩,⟨(R Z2100 u72 72),(R (R Z7595 u92 92) u122 122),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u45 Z3119 45)⟩,⟨⟨Z244,(R (R Z5870 u60 60) u124 124),Z244,Z244⟩,⟨Z1313,(R (R Z7066 u16 16) u122 122),Z1313,Z1313⟩,⟨(R u109 Z2321 109),(R (R (R Z7796 u64 64) u122 122) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩,⟨⟨(R u107 Z548 107),(R Z6280 u16 16),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1563,(R Z7263 u122 122),Z1563,Z1563⟩,(R u113 Z2555 113),Z3868⟩,⟨⟨(R Z908 u17 17),Z6612,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1859,(R Z7365 u16 16),Z1859,Z1859⟩,(R u102 Z2780 102),Z5276⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5721 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,(R Z6929 u16 16),Z1135,Z1135⟩,⟨(R u43 Z2214 43),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z6016,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1339,Z7140,Z1339,Z1339⟩,(R u109 (R u102 Z2360 102) 109),Z3618⟩,⟨⟨Z604,(R Z6356 u24 24),Z604,Z604⟩,⟨(R u23 Z1592 23),(R (R Z7305 u16 16) u122 122),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2628,Z4932⟩,⟨⟨Z970,Z6722,Z970,Z970⟩,⟨(R u102 Z1975 102),(R Z7411 u24 24),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2834,(R (R Z5368 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5749 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1163 23),(R Z6971 u24 24),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2237 107),(R Z7669 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3317⟩,⟨⟨(R u65 Z437 65),(R (R Z6098 u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z7184 u16 16),Z1399,Z1399⟩,(R (R Z2460 u16 16) u64 64),Z3715⟩,⟨⟨(R u14 Z688 14),(R (R Z6448 u64 64) u128 128),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1654,(R Z7323 u16 16),Z1654,Z1654⟩,(R Z2680 u124 124),(R (R Z5002 u29 29) u93 93)⟩,⟨⟨Z1004,(R Z6770 u16 16),Z1004,Z1004⟩,⟨Z2018,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2018,Z2018⟩,Z2873,(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z5799 u60 60) u124 124),Z187,Z187⟩,⟨(R (R Z1275 u17 17) u29 29),Z7005,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨(R u107 Z2275 107),(R (R Z7739 u92 92) u122 122),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3451⟩,⟨⟨Z501,(R Z6188 u24 24),Z501,Z501⟩,⟨Z1430,(R Z7227 u24 24),Z1430,Z1430⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨Z774,(R (R (R Z6490 u24 24) u64 64) u128 128),Z774,Z774⟩,⟨(R u102 Z1774 102),(R (R (R Z7341 u16 16) u24 24) u122 122),(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2749,(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R Z1041 u92 92),Z6850,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2058 8),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2966,(R (R Z5595 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5677 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R (R Z6916 u64 64) u128 128),Z1123,Z1123⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7599,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z5960,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1317,Z7098,Z1317,Z1317⟩,⟨(R u109 Z2325 109),Z7803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u107 Z557 107),Z6296,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z7286 u64 64) u128 128),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u49 Z2576 49),Z3876⟩,⟨⟨Z923,(R (R Z6650 u64 64) u128 128),Z923,Z923⟩,⟨Z1879,(R Z7373 u16 16),Z1879,Z1879⟩,(R u23 Z2796 23),Z5296⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5733 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R Z6934 u24 24),Z1139,Z1139⟩,⟨(R u43 Z2224 43),(R (R (R Z7650 u24 24) u92 92) u122 122),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u8 Z357 8),Z6046,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1355 u92 92) u122 122),Z7163,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u45 (R u43 Z2393 43) 45),Z3633⟩,⟨⟨Z613,Z6384,Z613,Z613⟩,⟨Z1617,(R Z7309 u16 16),Z1617,Z1617⟩,(R Z2650 u60 60),Z4942⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z6736 u24 24),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u102 Z1984 102),(R (R Z7422 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R Z2838 u87 87),(R (R Z5372 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1167 23),(R Z6976 u24 24),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2241 107),(R Z7682 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3339⟩,⟨⟨Z459,Z6112,Z459,Z459⟩,⟨(R Z1407 u92 92),(R Z7190 u24 24),(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2483,Z3758⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z6458 u24 24),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7327 u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2708 113),(R (R Z5010 u29 29) u93 93)⟩,⟨⟨Z1018,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1018,Z1018⟩,⟨Z2029,(R Z7459 u122 122),Z2029,Z2029⟩,Z2885,(R (R Z5459 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5816,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1284,(R (R Z7015 u64 64) u128 128),Z1284,Z1284⟩,⟨(R u45 Z2301 45),(R (R Z7764 u92 92) u122 122),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩,⟨⟨(R Z508 u78 78),(R Z6234 u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u14 Z1531 14),(R Z7234 u24 24),(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨Z810,(R Z6552 u92 92),Z810,Z810⟩,⟨(R u43 Z1801 43),(R Z7347 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2762,(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z6858,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨(R u8 Z2068 8),(R (R Z7563 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2999,(R (R (R (R Z5605 u29 29) u60 60) u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5705 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1127,(R (R Z6920 u16 16) u24 24),Z1127,Z1127⟩,⟨Z2178,(R (R Z7611 u64 64) u128 128),Z2178,Z2178⟩,Z3176⟩,⟨⟨(R u8 Z309 8),(R Z5982 u24 24),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1321,(R Z7111 u24 24),Z1321,Z1321⟩,⟨(R u45 Z2332 45),(R (R Z7816 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3572⟩,⟨⟨(R Z586 u16 16),(R Z6312 u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1578,(R (R (R Z7292 u64 64) u122 122) u128 128),Z1578,Z1578⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨(R Z930 u81 81),Z6692,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1887,(R Z7383 u16 16),Z1887,Z1887⟩,(R u23 Z2805 23),(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5737 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R Z6947 u24 24),Z1144,Z1144⟩,⟨(R u107 Z2228 107),(R Z7654 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3237⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z6056 u24 24),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1361,(R Z7174 u16 16),Z1361,Z1361⟩,(R u109 (R u107 Z2419 107) 109),Z3641⟩,⟨⟨(R Z617 u92 92),(R Z6404 u24 24),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1625,(R Z7314 u16 16),Z1625,Z1625⟩,(R Z2654 u60 60),(R (R Z4980 u29 29) u93 93)⟩,⟨⟨Z989,(R Z6748 u16 16),Z989,Z989⟩,⟨(R u102 Z1989 102),(R Z7429 u24 24),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2843,Z5381⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5770,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1240,(R (R Z6980 u24 24) u122 122),Z1240,Z1240⟩,⟨(R u43 Z2246 43),(R (R (R (R Z7687 u24 24) u64 64) u122 122) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3393⟩,⟨⟨Z475,(R Z6124 u24 24),Z475,Z475⟩,⟨(R Z1411 u92 92),(R Z7200 u122 122),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2490 49),Z3762⟩,⟨⟨(R Z747 u16 16),(R Z6468 u24 24),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z7332 u16 16) u24 24),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2718 113),Z5019⟩,⟨⟨Z1027,Z6809,Z1027,Z1027⟩,⟨Z2044,(R (R Z7485 u64 64) u128 128),Z2044,Z2044⟩,Z2893,Z5477⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5851 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (R Z7036 u64 64) u122 122) u128 128),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u45 Z2312 45),(R (R Z7775 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463⟩,⟨⟨(R u43 Z519 43),(R Z6244 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u14 Z1535 14),Z7244,(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z6566 u64 64) u92 92) u128 128),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z7354 u16 16) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2771,(R (R Z5247 u29 29) u93 93)⟩,⟨⟨Z1095,Z6874,Z1095,Z1095⟩,⟨(R u102 Z2078 102),(R Z7571 u24 24),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R u107 Z3037 107),Z5620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5715 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,(R Z6924 u16 16),Z1131,Z1131⟩,⟨(R Z2205 u122 122),(R (R Z7629 u64 64) u128 128),(R Z2205 u122 122),(R Z2205 u122 122)⟩,Z3193⟩,⟨⟨Z344,Z5994,Z344,Z344⟩,⟨Z1325,(R (R (R Z7117 u24 24) u64 64) u128 128),Z1325,Z1325⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7845 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3613⟩,⟨⟨(R Z591 u16 16),(R (R Z6346 u64 64) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1582,(R Z7296 u16 16),Z1582,Z1582⟩,(R u113 Z2614 113),Z3886⟩,⟨⟨(R Z934 u81 81),(R (R (R Z6710 u64 64) u122 122) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2819,(R (R Z5352 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5745 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1159 23),Z6963,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2233 107),(R (R Z7658 u24 24) u122 122),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3260 u128 128)⟩,⟨⟨Z406,Z6072,Z406,Z406⟩,⟨Z1383,(R (R Z7178 u16 16) u92 92),Z1383,Z1383⟩,(R Z2456 u64 64),Z3684⟩,⟨⟨(R u109 Z657 109),Z6432,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,Z2673,(R (R Z4988 u60 60) u124 124)⟩,⟨⟨Z997,(R Z6766 u16 16),Z997,Z997⟩,⟨(R u102 Z1993 102),(R Z7442 u122 122),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R (R Z2865 u24 24) u64 64),(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5776 u60 60) u124 124),Z175,Z175⟩,⟨(R (R Z1250 u72 72) u87 87),Z7001,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2269 107),(R (R Z7704 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3432⟩,⟨⟨Z488,Z6160,Z488,Z488⟩,⟨Z1421,(R Z7217 u92 92),Z1421,Z1421⟩,(R u113 Z2507 113),Z3771⟩,⟨⟨Z755,(R Z6478 u24 24),Z755,Z755⟩,⟨(R (R Z1756 u33 33) u38 38),(R (R Z7337 u16 16) u24 24),(R (R Z1756 u33 33) u38 38),(R (R Z1756 u33 33) u38 38)⟩,(R u113 Z2726 113),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R Z1036 u92 92),(R Z6820 u24 24),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2054,(R (R Z7502 u24 24) u92 92),Z2054,Z2054⟩,(R Z2942 u122 122),Z5499⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5860 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1309,(R (R Z7052 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u109 Z2316 109),(R (R Z7786 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩,⟨⟨(R u43 Z530 43),(R (R Z6254 u16 16) u92 92),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1541 u29 29),(R Z7253 u92 92),(R Z1541 u29 29),(R Z1541 u29 29)⟩,(R u113 Z2549 113),Z3848⟩,⟨⟨Z894,Z6592,Z894,Z894⟩,⟨Z1849,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1849,Z1849⟩,Z2775,(R (R (R (R Z5265 u29 29) u60 60) u93 93) u124 124)⟩,⟨⟨Z1103,(R Z6885 u16 16),Z1103,Z1103⟩,⟨(R u102 Z2086 102),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u107 Z3045 107),(R (R Z5647 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5660 u29 29) u60 60) u93 93) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1114,Z6906,Z1114,Z1114⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z247,Z5871,Z247,Z247⟩,⟨Z1314,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1314,Z1314⟩,⟨(R u109 Z2322 109),Z7797,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R u107 Z551 107),(R Z6284 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z7264 u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u113 Z2558 113),Z3873⟩,⟨⟨Z920,(R (R Z6626 u64 64) u128 128),Z920,Z920⟩,⟨Z1873,(R Z7366 u16 16),Z1873,Z1873⟩,Z2782,(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5722 u29 29) u60 60) u93 93) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,(R (R Z6930 u16 16) u122 122),Z1136,Z1136⟩,⟨(R u43 Z2221 43),(R (R Z7644 u24 24) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z6020,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1341,(R (R Z7144 u64 64) u128 128),Z1341,Z1341⟩,(R u109 Z2361 109),Z3619⟩,⟨⟨Z606,(R Z6364 u92 92),Z606,Z606⟩,⟨Z1604,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1604,Z1604⟩,Z2634,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨Z971,(R (R Z6730 u64 64) u128 128),Z971,Z971⟩,⟨(R u102 Z1979 102),Z7414,(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2835 u87 87),(R (R Z5369 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5750 u29 29) u60 60) u93 93) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1164 23),(R (R Z6972 u24 24) u92 92),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2238 107),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3324⟩,⟨⟨(R u65 Z440 65),(R (R Z6100 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z7185 u16 16),Z1400,Z1400⟩,Z2476,Z3716⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R Z6450 u24 24),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1659,(R Z7324 u16 16),Z1659,Z1659⟩,(R u49 Z2682 49),(R (R Z5003 u29 29) u93 93)⟩,⟨⟨Z1005,(R Z6773 u16 16),Z1005,Z1005⟩,⟨Z2020,Z7454,Z2020,Z2020⟩,Z2876,(R (R Z5454 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5811 u60 60) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1278 u17 17),Z7006,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u107 Z2277 107),(R (R (R Z7740 u64 64) u92 92) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3452⟩,⟨⟨Z505,Z6198,Z505,Z505⟩,⟨(R Z1435 u60 60),(R (R Z7228 u24 24) u92 92),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3800⟩,⟨⟨Z775,(R (R (R Z6492 u24 24) u64 64) u128 128),Z775,Z775⟩,⟨(R u102 Z1775 102),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2756,(R (R Z5055 u60 60) u124 124)⟩,⟨⟨Z1042,Z6851,Z1042,Z1042⟩,⟨(R u8 Z2059 8),Z7531,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2968 u60 60),(R (R Z5598 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5690 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,(R Z6917 u16 16),Z1124,Z1124⟩,⟨Z2155,Z7601,Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5966 u16 16),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1318,Z7102,Z1318,Z1318⟩,⟨(R u109 Z2327 109),(R (R Z7807 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3517⟩,⟨⟨(R u107 Z558 107),Z6300,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1571 u78 78),(R Z7288 u122 122),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u49 Z2579 49),Z3877⟩,⟨⟨Z924,Z6674,Z924,Z924⟩,⟨Z1884,(R Z7374 u16 16),Z1884,Z1884⟩,(R u23 Z2797 23),(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5734 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z6937,Z1140,Z1140⟩,⟨(R u43 Z2225 43),(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u8 Z360 8),Z6048,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z7169 u64 64) u128 128),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u45 (R u43 Z2394 43) 45),Z3635⟩,⟨⟨(R Z614 u92 92),Z6386,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z7310 u16 16) u92 92),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,Z2651,(R (R Z4949 u60 60) u124 124)⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z6741,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u102 Z1985 102),(R Z7423 u24 24),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R Z2839 u87 87),Z5373⟩⟩,⟨⟨⟨Z139,Z5757,Z139,Z139⟩,⟨(R u23 Z1168 23),(R Z6977 u24 24),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2242,(R (R Z7683 u24 24) u122 122),Z2242,Z2242⟩,Z3357⟩,⟨⟨(R u14 Z466 14),Z6116,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1408 u92 92),Z7191,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R Z2484 u128 128),Z3759⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R Z6460 u24 24),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7328 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2712 113),(R (R Z5011 u29 29) u93 93)⟩,⟨⟨Z1019,(R Z6781 u24 24),Z1019,Z1019⟩,⟨Z2032,(R (R Z7460 u64 64) u128 128),Z2032,Z2032⟩,(R Z2887 u128 128),(R (R (R (R Z5461 u29 29) u60 60) u93 93) u124 124)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5847 u60 60) u124 124),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z7021 u64 64) u128 128),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩,⟨⟨Z509,(R Z6236 u16 16),Z509,Z509⟩,⟨Z1532,(R (R Z7236 u24 24) u122 122),Z1532,Z1532⟩,(R u49 Z2525 49),Z3817⟩,⟨⟨Z813,(R Z6554 u92 92),Z813,Z813⟩,⟨(R u107 Z1815 107),(R Z7348 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u102 Z2763 102),Z5221⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z6862 u64 64) u128 128),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u8 Z2069 8),(R (R Z7568 u24 24) u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u43 Z3011 43),(R (R Z5606 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5712 u29 29) u93 93),Z35,Z35⟩,⟨Z1128,(R Z6921 u16 16),Z1128,Z1128⟩,⟨(R Z2202 u122 122),(R (R Z7617 u64 64) u128 128),(R Z2202 u122 122),(R Z2202 u122 122)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z5984 u24 24),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1322,(R Z7112 u24 24),Z1322,Z1322⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7829 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3581⟩,⟨⟨(R Z587 u16 16),Z6320,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1579,(R Z7293 u16 16),Z1579,Z1579⟩,(R u113 Z2604 113),Z3882⟩,⟨⟨(R Z931 u81 81),(R (R Z6698 u64 64) u128 128),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1888,(R (R Z7386 u16 16) u122 122),Z1888,Z1888⟩,(R u23 Z2807 23),(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5740 u29 29) u60 60) u93 93) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,(R (R Z6958 u64 64) u128 128),Z1145,Z1145⟩,⟨(R u107 Z2229 107),(R Z7655 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3250⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z6058,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1362,(R Z7175 u16 16),Z1362,Z1362⟩,(R u109 (R u107 Z2420 107) 109),Z3654⟩,⟨⟨Z618,(R Z6412 u92 92),Z618,Z618⟩,⟨Z1626,(R Z7315 u16 16),Z1626,Z1626⟩,Z2664,Z4982⟩,⟨⟨Z991,(R (R Z6763 u64 64) u128 128),Z991,Z991⟩,⟨(R u102 Z1990 102),(R Z7430 u24 24),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2846,(R (R Z5387 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5771 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1242,(R (R (R Z6981 u24 24) u64 64) u128 128),Z1242,Z1242⟩,⟨(R u43 Z2247 43),(R Z7693 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3395⟩,⟨⟨(R u14 Z477 14),(R Z6132 u92 92),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1414,(R (R Z7201 u64 64) u128 128),Z1414,Z1414⟩,(R u49 Z2496 49),Z3763⟩,⟨⟨(R Z748 u16 16),(R Z6470 u24 24),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R (R (R Z7333 u16 16) u24 24) u92 92),Z1731,Z1731⟩,(R u113 Z2719 113),(R (R Z5026 u60 60) u124 124)⟩,⟨⟨Z1028,Z6813,Z1028,Z1028⟩,⟨Z2046,(R (R (R Z7488 u64 64) u122 122) u128 128),Z2046,Z2046⟩,(R u49 Z2902 49),(R (R Z5478 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5852,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z7037 u16 16),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 Z2313 109),Z7778,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3464⟩,⟨⟨(R u43 Z521 43),(R (R Z6246 u16 16) u24 24),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u14 Z1536 14),(R Z7246 u122 122),(R u14 Z1536 14),(R u14 Z1536 14)⟩,(R u49 Z2529 49),Z3842⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z6574,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z7356 u16 16) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u102 Z2772 102),(R (R Z5255 u60 60) u124 124)⟩,⟨⟨Z1100,(R (R Z6880 u64 64) u128 128),Z1100,Z1100⟩,⟨Z2080,(R Z7573 u24 24),Z2080,Z2080⟩,(R u107 Z3041 107),(R (R Z5622 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5716 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,(R Z6925 u16 16),Z1132,Z1132⟩,⟨(R Z2206 u122 122),(R (R (R Z7632 u64 64) u122 122) u128 128),(R Z2206 u122 122),(R Z2206 u122 122)⟩,Z3204⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z6000,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1326,(R Z7133 u92 92),Z1326,Z1326⟩,⟨(R u109 Z2356 109),(R (R (R Z7848 u64 64) u122 122) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩,⟨⟨Z592,(R (R Z6348 u64 64) u128 128),Z592,Z592⟩,⟨(R u23 Z1589 23),(R (R Z7297 u16 16) u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2616 113),Z4924⟩,⟨⟨Z936,(R (R (R Z6712 u64 64) u122 122) u128 128),Z936,Z936⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2821,(R (R Z5360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5746 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1160 23),Z6964,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2234 107),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z414 1),Z6084,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R Z7179 u16 16),Z1385,Z1385⟩,(R Z2457 u16 16),Z3708⟩,⟨⟨(R u109 Z659 109),Z6436,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7320 u16 16) u24 24),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R Z2675 u124 124),(R (R Z4991 u29 29) u93 93)⟩,⟨⟨Z998,(R (R Z6767 u16 16) u24 24),Z998,Z998⟩,⟨(R u102 Z1994 102),(R (R Z7443 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R (R Z2866 u24 24) u64 64),Z5431⟩⟩,⟨⟨⟨Z176,Z5779,Z176,Z176⟩,⟨(R (R Z1251 u72 72) u87 87),Z7002,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2270 107),(R Z7728 u122 122),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3433⟩,⟨⟨Z489,(R (R Z6168 u64 64) u128 128),Z489,Z489⟩,⟨Z1424,Z7218,Z1424,Z1424⟩,(R u113 Z2508 113),Z3774⟩,⟨⟨Z758,(R Z6482 u24 24),Z758,Z758⟩,⟨(R u102 Z1768 102),(R (R Z7338 u16 16) u24 24),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2731,Z5047⟩,⟨⟨(R Z1037 u92 92),(R Z6823 u24 24),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2055,(R Z7503 u24 24),Z2055,Z2055⟩,Z2952,(R (R Z5507 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5863 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R Z7053 u16 16),Z1310,Z1310⟩,⟨(R u109 Z2317 109),(R (R Z7790 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩,⟨⟨(R u43 Z531 43),(R (R Z6256 u16 16) u92 92),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1556,(R (R Z7255 u92 92) u122 122),Z1556,Z1556⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨(R Z904 u17 17),(R Z6594 u122 122),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1850,(R Z7362 u16 16),Z1850,Z1850⟩,(R u102 Z2776 102),(R (R Z5266 u29 29) u93 93)⟩,⟨⟨Z1104,(R Z6889 u24 24),Z1104,Z1104⟩,⟨(R u102 Z2087 102),(R Z7578 u92 92),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R Z3047 u124 124),(R (R Z5650 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21352 ok21352)
