import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s38607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 765699907515662356) (lf 57349)) (node (lf 15637749925) (lf 11274616848) (lf 134153170223166) (lf 15637749925)) (node (lf 13490495625) (lf 9372080983420424912926) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579047833768) (lf 9150593983432754987092) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900812293645844612) (lf 3309941) (lf 11141382182) (lf 900812293645844612)) (node (lf 7449485355) (lf 1117009263874179088) (lf 7449485355) (lf 7449485355)) (node (lf 131956429406412) (lf 139649520484396) (lf 131956429406412) (lf 131956429406412)) (node (lf 1144046262788374734) (lf 1004399485335765034) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10403111059) (lf 756694358199435294) (lf 9002812838871671652388) (lf 10403111059)) (node (lf 64325524299797) (lf 13825064988) (lf 64325524299797) (lf 64325524299797)) (node (lf 1007643) (lf 113261912113206) (lf 1007643) (lf 1007643)) (node (lf 16712130743) (lf 6936714436824497684488) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140077751713934) (lf 16643981379) (lf 104465013653546) (lf 8191210140077751713934)) (node (lf 139650863194270) (lf 918821190502875166) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990819) (lf 138553498501216) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 6567806579146423091212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3359055) (lf 9002749779680795328532) (lf 1597587)) (node (lf 33538393350187) (lf 100059182432272) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 7822239234749645635624) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 14966390792) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 3506557) (lf 1071953479075741744) (lf 42333143932939)) (node (lf 7449600015) (lf 900806791724777500) (lf 7449600015) (lf 7449600015)) (node (lf 9003002018649834406036) (lf 13422362676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 1062965522482430002) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237139) (lf 92369915904040) (lf 9003056033251550101540) (lf 1237139)) (node (lf 16577388711) (lf 1117002666804314140) (lf 16577388711) (lf 16577388711)) (node (lf 1810525) (lf 9371846809433940754486) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 8560081958509419560968) (lf 16712130793) (lf 16712130793))) (node (node (lf 88253503491431971867082756) (lf 918844280247222307) (lf 8707709976285125509168) (lf 88253503491431971867082756)) (node (lf 12953559201) (lf 9371765731446508404766) (lf 12953559201) (lf 12953559201)) (node (lf 15638241445) (lf 9371864829330008408128) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 97865930522636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 9002803822876323872788) (lf 13221568645)) (node (lf 59927477723173) (lf 1116992771199516688) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611405) (lf 9150449844055423057960) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 950362884998135822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112161729912970) (lf 107215269134352) (lf 12751994942) (lf 112161729912970)) (node (lf 35737416605713) (lf 1080956277062172700) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777815) (lf 1135012667535654964) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 1062977069569114216) (lf 2007157) (lf 2007157))) (node (node (lf 1777825) (lf 107215269134388) (lf 8781496947082539794470) (lf 1777825)) (node (lf 35738221977629) (lf 1117015860944044060) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353229) (lf 113262583201856) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 134149546344456) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127005875298439) (lf 1135030259721961539) (lf 130853695766576) (lf 127005875298439)) (node (lf 125908377247941) (lf 8855301933377975222302) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 9150666030031676768320) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 134149814779916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 134150351650836) (lf 11208351879)) (node (lf 103915728511117) (lf 1008911876090232848) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714383) (lf 954857684640104492) (lf 16040714383) (lf 16040714383)) (node (lf 8523751535) (lf 122608298491966) (lf 8523751535) (lf 8523751535))) (node (node (lf 927828394254614662) (lf 105564055535644) (lf 6567806592340562624548) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 105557411659804) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101272277) (lf 1008922871206674484) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 8707502788712033533960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038557708) (lf 1135014320695902262) (lf 8707655929791062081578) (lf 10478164998020038557708)) (node (lf 35738356211743) (lf 9371702681051725103134) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 136353133035596) (lf 843877) (lf 843877)) (node (lf 1139548160517701820) (lf 855771899526365196) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727649128457) (lf 131948911755280) (lf 8707746011679214305340) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 9150512888952648220702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 9150512914241415659596) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211569) (lf 6936768483318561112078) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 855771900063236116) (lf 1138821)) (node (lf 128104984289417) (lf 1080956277062172688) (lf 130857453863016) (lf 128104984289417)) (node (lf 14564270217) (lf 11274715176) (lf 14564270217) (lf 14564270217)) (node (lf 7315742763) (lf 9372026969911710318676) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3424633) (lf 855777398426681386) (lf 2885787659)) (node (lf 4228259855) (lf 1117024657037197328) (lf 4228259855) (lf 4228259855)) (node (lf 1745107) (lf 9298077842039919706156) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 950362887279837232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 864780749256523806) (lf 8707709969688055742500) (lf 1220629)) (node (lf 34638307680295) (lf 16643981340) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810635) (lf 136351656640566) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 90169080578056) (lf 17114783927) (lf 17114783927))) (node (node (lf 15101075617) (lf 17046986878) (lf 9003074050948594499626) (lf 15101075617)) (node (lf 1441187619047702576) (lf 1080950779504132126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 139654083887216) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 8707628891700623392780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 7010510426915794632724) (lf 1409359877)) (node (lf 24741897609229) (lf 112155286732816) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153092) (lf 113260972589096) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792233005) (lf 1004392886252634124) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217707533) (lf 3408255) (lf 855781796473192498) (lf 42334217707533)) (node (lf 4362477613) (lf 1080950779503951900) (lf 4362477613) (lf 4362477613)) (node (lf 974937) (lf 15033172020) (lf 974937) (lf 974937)) (node (lf 16175177961) (lf 1044951124644003900) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546515) (lf 954870334661230632) (lf 134151425392676) (lf 10671546515)) (node (lf 1581239) (lf 1008918473160097820) (lf 1581239) (lf 1581239)) (node (lf 6510321693) (lf 7822347328837284118582) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 97865662087176) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414894044026257412) (lf 1117004865827602467) (lf 7231979457584931782704) (lf 88255274414894044026257412)) (node (lf 565315) (lf 113260301500446) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9150512907644345892928) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 9002857861673805905932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 9002812830075578630164) (lf 11074183301)) (node (lf 103915728511147) (lf 13422362640) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 9298077839840896450600) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 116009215361044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973575) (lf 136352529055760) (lf 15839002732) (lf 1140973575)) (node (lf 62126769446953) (lf 94561490010140) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827015) (lf 1080973869248479284) (lf 1827015) (lf 1827015)) (node (lf 68727597867061) (lf 15571083368) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080612379) (lf 123151745310772) (lf 8781505954281794551846) (lf 2080612379)) (node (lf 33538661785629) (lf 1135043453861691420) (lf 33538661785629) (lf 33538661785629)) (node (lf 778271) (lf 136352327729216) (lf 778271) (lf 778271)) (node (lf 14020088513050138345532) (lf 720657313635139596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322021408760414342) (lf 1135039060579942512) (lf 8560145031993947045938) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 7600959365160463040542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 9150503904843137646664) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 765699907113009166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 801730904363253796) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1144019866924613648) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101190349) (lf 1135001672419278892) (lf 15101190349) (lf 15101190349)) (node (lf 8523735119) (lf 1004393987374891044) (lf 8523735119) (lf 8523735119))) (node (node (lf 26939175837705) (lf 112163272884252) (lf 93469494558756) (lf 26939175837705)) (node (lf 100067571941522) (lf 123151745187868) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711950553) (lf 1080987063388209204) (lf 16711950553) (lf 16711950553)) (node (lf 1117027414004498644) (lf 81372987424776) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 8560090984400371990570) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 7084324430306089467934) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 123159127523406) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529118) (lf 1071944681640542220) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 92919941079177) (lf 774706000279355408) (lf 9003056046445689634876) (lf 92919941079177)) (node (lf 57729259970569) (lf 8855392005370522796062) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 9371954907919625748556) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 7010609502809062080526) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 6125057704176870785044) (lf 1138823)) (node (lf 10994736873683535806474) (lf 94561490010128) (lf 134156391448686) (lf 10994736873683535806474)) (node (lf 1663051) (lf 954855485616848936) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 9372063014101892137072) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3539321) (lf 1098971778305130538) (lf 11476770955)) (node (lf 2886000655) (lf 1144050653250650128) (lf 2886000655) (lf 2886000655)) (node (lf 1744981) (lf 864791188308672564) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 950367285326413872) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981059645083369476) (lf 954852741804097566) (lf 8560145024297365651492) (lf 10182981059645083369476)) (node (lf 12819292339) (lf 918839882200645660) (lf 12819292339) (lf 12819292339)) (node (lf 2056415) (lf 7600923349557583544374) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 7010510420318724866056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 352291) (lf 918841539252813888) (lf 7010564485504485965872) (lf 352291)) (node (lf 175926223028272) (lf 100066161770526) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 7527172407557188288576) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 6936741465019331723284) (lf 2483134469)) (node (lf 59926403964941) (lf 136347495333904) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601103884) (lf 138549740404776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824868412175078228012) (lf 1004406080392364044) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 855787294031331388) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 819747494782369820) (lf 3288670225) (lf 3288670225)) (node (lf 778263) (lf 17046683700) (lf 778263) (lf 778263)) (node (lf 1085498367919587504) (lf 14161510460) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237141) (lf 94568939159596) (lf 7010555472807673069606) (lf 1237141)) (node (lf 2039991) (lf 1144026463994478620) (lf 2039991) (lf 2039991)) (node (lf 8389369933) (lf 9371900852629469298742) (lf 8389369933) (lf 8389369933)) (node (lf 8523833459) (lf 7231979435594699227144) (lf 8523833459) (lf 8523833459))) (node (node (lf 1026915284316102818) (lf 1008922871206674467) (lf 9002866888664269963312) (lf 1026915284316102818)) (node (lf 1613893) (lf 136350046027806) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8855392024062220468288) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 104463000387596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3162467) (lf 103364025614356) (lf 1105927)) (node (lf 95119232770189) (lf 15033171984) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339946054) (lf 8855446054063609479208) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368016167116) (lf 1062965520469164052) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301854223) (lf 107212987154460) (lf 6567788577942053109796) (lf 5301854223)) (node (lf 106114751766697) (lf 927836086473162780) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002143725928598) (lf 1080976068271767604) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 64328208916533) (lf 15973736558) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10671579275) (lf 136352529055796) (lf 9003056034351061729318) (lf 10671579275)) (node (lf 139101174472877) (lf 92369580261406) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826975) (lf 123158724870216) (lf 1826975) (lf 1826975)) (node (lf 139105067180221) (lf 7010429357724455305228) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 22542605918217) (lf 94560953008144) (lf 127555295051826) (lf 22542605918217)) (node (lf 1630279) (lf 9298059819944828796958) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 9298113886230101524552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 1098966279539032078) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 1044925284241702948) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 1144024264971190288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16175079631) (lf 105564659515436) (lf 16175079631) (lf 16175079631)) (node (lf 140203907735783) (lf 1004406082002976804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225005488064806920) (lf 123156241842204) (lf 8560081973902582349860) (lf 1225005488064806920)) (node (lf 33538661834789) (lf 12214255644) (lf 33538661834789) (lf 33538661834789)) (node (lf 2040025) (lf 1117024657037197364) (lf 2040025) (lf 2040025)) (node (lf 8523817079) (lf 792721504474628104) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282395) (lf 13826023502) (lf 7231970447087142141994) (lf 105014166282395)) (node (lf 8523341855) (lf 7822194193255813709854) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 139651802185806) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 6493992581253686394892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104984289447) (lf 864777994168942608) (lf 130854501072956) (lf 128104984289447)) (node (lf 12101532535098123534344) (lf 9150593953745941037086) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803273) (lf 8265096221399022469198) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 104463134605326) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 6936714443421567451156) (lf 1204363)) (node (lf 1053936882281627786) (lf 918828887084204048) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 1134999473396023336) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1004393985495842824) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3391869) (lf 855780696961564720) (lf 13624500363)) (node (lf 7449436175) (lf 86864908501020) (lf 7449436175) (lf 7449436175)) (node (lf 102762974726248130400632852) (lf 1116992771199516724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138928) (lf 14161412144) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 116558232961156) (lf 1134996726899245086) (lf 104464611000356) (lf 116558232961156)) (node (lf 12819292327) (lf 1080969471201902620) (lf 12819292327) (lf 12819292327)) (node (lf 1728667) (lf 9298023804341949300790) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 91268592222216) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 1080971125838446656) (lf 97868346441776) (lf 1400995)) (node (lf 12953575601) (lf 7822239229252087496734) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 8265060184905422045248) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 96766418878476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 6936768486617095995412) (lf 4630814725)) (node (lf 33538393350157) (lf 864791188308672528) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871693) (lf 7600923341861002149928) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 14966423564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835717) (lf 13086654480) (lf 1098981673909780540) (lf 112711552835717)) (node (lf 7583703057) (lf 918826688060915740) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038938879508502) (lf 954868679756480564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 14161526846) (lf 16443662515) (lf 16443662515))) (node (node (lf 1319061) (lf 1080971124496269356) (lf 8560090982201348735014) (lf 1319061)) (node (lf 2039977) (lf 1080980466318344220) (lf 2039977) (lf 2039977)) (node (lf 15101305037) (lf 9298276005921082507318) (lf 15101305037) (lf 15101305037)) (node (lf 16980599019) (lf 104462731952136) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 1117009268907638868) (lf 8707908134668730171440) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8855446067257749012544) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 8781713105571002810380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 107762072190996) (lf 2617368583)) (node (lf 130303739125901) (lf 17046683664) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 9372026945722454507560) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 122606553661476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394254614662) (lf 100066497314844) (lf 8781397866791225835556) (lf 927828394254614662)) (node (lf 105564995944616) (lf 1135001672419213340) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120901717) (lf 1008919572671742004) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 720652915320127496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164980977407000588) (lf 12215148598) (lf 6567833617236861780010) (lf 10478164980977407000588)) (node (lf 16912982188) (lf 8264898036627138740254) (lf 16912982188) (lf 16912982188)) (node (lf 193520556818524) (lf 139651399532616) (lf 193520556818524) (lf 193520556818524)) (node (lf 139104127525053) (lf 747685508469276684) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727112241161) (lf 109955994845200) (lf 8707718990081450033212) (lf 57727112241161)) (node (lf 13490512007) (lf 9298077834343338311710) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 9298276015816687157320) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 90169483231246) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520455) (lf 3441009) (lf 765703206855852070) (lf 11342520455)) (node (lf 8707709976289488437388) (lf 1080977167783411728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079625) (lf 123156845821996) (lf 16175079625) (lf 16175079625)) (node (lf 140203773452495) (lf 14966620196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 136350381572124) (lf 6936777502612443775012) (lf 1812127763)) (node (lf 64324987412517) (lf 1144014369366392860) (lf 64324987412517) (lf 64324987412517)) (node (lf 680011) (lf 1144052852273938484) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 10738532360) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191075032088930599054) (lf 16107462768) (lf 103365502009386) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 819741997224329246) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 138552693194836) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678942) (lf 8707601870102859120652) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11879653541) (lf 1116979577059786768) (lf 8781695118660283990078) (lf 11879653541)) (node (lf 15638012103) (lf 9298239963929923944478) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 9371900865823608832078) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473729) (lf 130851414065166) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 792721505279934484) (lf 90119)) (node (lf 128104447385737) (lf 864783491727163408) (lf 129755526299716) (lf 128104447385737)) (node (lf 128107668906181) (lf 94569274638376) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052578913616040) (lf 9298167936022699835476) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1138699) (lf 3252619) (lf 792727003643379754) (lf 1138699)) (node (lf 4228259879) (lf 1135023662652096528) (lf 4228259879) (lf 4228259879)) (node (lf 131956429406408) (lf 8855337969871575646252) (lf 131956429406408) (lf 131956429406408)) (node (lf 1144046262788341966) (lf 1004406082405629994) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013723795) (lf 89620801290270) (lf 97867541135396) (lf 12013723795)) (node (lf 64324987297813) (lf 14227767324) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 116560447045686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 7010501413119470108680) (lf 17114783987) (lf 17114783987))) (node (node (lf 12953329823) (lf 16644595832) (lf 8707746001783609655338) (lf 12953329823)) (node (lf 1144019871287656606) (lf 927828389891833886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 6936741460621285212172) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 426000) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 9150404808059149271080) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 950340894631034892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944059559941) (lf 3539325) (lf 1098975076840013872) (lf 15944059559941)) (node (lf 11142328850567661928462) (lf 918821190502694940) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 9002984002601856041108) (lf 13690830900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194345) (lf 14161428530) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302679) (lf 11275624488) (lf 127554355527716) (lf 1302679)) (node (lf 105015642742935) (lf 1135017065582231580) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 9150503894947532996662) (lf 6510321749) (lf 6510321749)) (node (lf 16712114409) (lf 96766150443016) (lf 16712114409) (lf 16712114409))) (node (node (lf 88255274414894044227608610) (lf 954875284275494988) (lf 8781496952580097933360) (lf 88255274414894044227608610)) (node (lf 106115557105825) (lf 105563719991326) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443613413) (lf 7822347334334842257472) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 7010609501709550452748) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 96766955749396) (lf 10000375941)) (node (lf 59926403915789) (lf 1135007169977434128) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 9371810772940340330536) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091597) (lf 1004407180038225934) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 112163272884240) (lf 13154648132) (lf 918828891447050372)) (node (lf 62126769446957) (lf 1116985074618007580) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728711) (lf 1144019866924613684) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 1062977070374420584) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1777801) (lf 116561319460916) (lf 9002857875967457067046) (lf 1777801)) (node (lf 68723839311925) (lf 1144037459110920220) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 116561118134336) (lf 794719) (lf 794719)) (node (lf 14020088513050675347548) (lf 720654015100207116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 819747502366670982) (lf 1135030264486920288) (lf 134152230699056) (lf 819747502366670982)) (node (lf 117111747289221) (lf 9150449838557864919070) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 9298239982621621616704) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 9002677718788222386190) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 747687708834709540) (lf 13355835527)) (node (lf 130304812916909) (lf 1080969471201902608) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 1008900880973856812) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 116011631378500) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 107215269134364) (lf 6936741473815424745508) (lf 9346855575561)) (node (lf 1466419) (lf 109955995041820) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1080980466318344244) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618513108) (lf 78074452492296) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 9002803834970951778346) (lf 1302559)) (node (lf 69823350956087) (lf 774706000816341022) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 138552156323916) (lf 876647) (lf 876647)) (node (lf 9335178535360133824700) (lf 882793497290637324) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10920940892388331929636) (lf 136347495137296) (lf 107764756545596) (lf 10920940892388331929636)) (node (lf 1646665) (lf 9298086841542593069086) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 9298086866831360507980) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 7010555459613533536270) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1044923084413141012) (lf 1204357)) (node (lf 15637749897) (lf 1116985074618007568) (lf 134155988795496) (lf 15637749897)) (node (lf 15638012041) (lf 864783491727261736) (lf 15638012041) (lf 15638012041)) (node (lf 7449960491) (lf 9298240000213807661152) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3449251) (lf 882798996190953514) (lf 2885804043)) (node (lf 7449600049) (lf 1135039055815114768) (lf 7449600049) (lf 7449600049)) (node (lf 1728707) (lf 9150539918246993887276) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 1004406082808283184) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801122323) (lf 878307491057238046) (lf 8781496945983028166692) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 16912449564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 138550679928886) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 6494001586253917896712) (lf 16577781943) (lf 16577781943))) (node (node (lf 123158188531870) (lf 17047249022) (lf 129753781469226) (lf 123158188531870)) (node (lf 1441187619047702576) (lf 1116979577059967006) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 138555109113976) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9002776796880513089548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 8560036929110215540756) (lf 2483101701)) (node (lf 59926403964965) (lf 113254932578320) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052438445024641036) (lf 116559507521576) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824881924623630630988) (lf 950356287794053132) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42334217805837) (lf 3441023) (lf 1044932980823097394) (lf 42334217805837)) (node (lf 3288702993) (lf 1116979577059786780) (lf 3288702993) (lf 3288702993)) (node (lf 729111) (lf 16107044916) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 1062965523153518652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546503) (lf 1008898686447255592) (lf 93469628776486) (lf 10671546503)) (node (lf 16711688375) (lf 1080976068271767580) (lf 16711688375) (lf 16711688375)) (node (lf 6241820749) (lf 9150512902146787754038) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 8560136001704948105224) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 1117004865827602499) (lf 8560145030894435418160) (lf 95119098552453)) (node (lf 1614019) (lf 116558836432926) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 9298086860234290741312) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 103363488743436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 97866467393556) (lf 13221666949)) (node (lf 97318390292621) (lf 13690830864) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 8855364989270316662824) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 950356288330924052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080514063) (lf 138551552344080) (lf 15973220462) (lf 2080514063)) (node (lf 62125695639569) (lf 11543085084) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023623) (lf 1135017065582231604) (lf 2023623) (lf 2023623)) (node (lf 66528306044981) (lf 1099008065611399276) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1946378259) (lf 123158389325876) (lf 9002866883166711824422) (lf 1946378259)) (node (lf 68723570810925) (lf 1144052852273938460) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843423) (lf 138551351017536) (lf 1843423) (lf 1843423)) (node (lf 14020088509751603462204) (lf 6272559594774731063308) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1035927981061849222) (lf 1135043458626453624) (lf 9002866889763781591090) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 7822320294045380313118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 9150512912042392404040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 792721504877281294) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3342701) (lf 846766900637040676) (lf 1122313)) (node (lf 130303739076749) (lf 1080973869248479248) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174932173) (lf 100067101294636) (lf 16174932173) (lf 16174932173)) (node (lf 110621361578709332567834702) (lf 1004396186398179364) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1224988445433233416) (lf 113260637044764) (lf 6567833613938326896676) (lf 1224988445433233416)) (node (lf 133053122240674) (lf 136347495333916) (lf 133053122240674) (lf 133053122240674)) (node (lf 1843417) (lf 1117015860944044084) (lf 1843417) (lf 1843417)) (node (lf 1135041812513980628) (lf 738678308946083848) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551960982613777367054) (lf 13423370312) (lf 8707664936990316838954) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 7379472335485979164702) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 131955220676686) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902398014) (lf 1098966279404814348) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447402149) (lf 86864908501008) (lf 127555966140476) (lf 128104447402149)) (node (lf 12101532535098123534404) (lf 9150539910550412492830) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835899593) (lf 9372026965513663807564) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 8560136005003482988558) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 6272631656766815633428) (lf 1204359)) (node (lf 94569476931722) (lf 819749693805658128) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302231115) (lf 1008898681950601256) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 9372081028500401651824) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3187075) (lf 11409817642) (lf 13624254603)) (node (lf 7449436199) (lf 1144052852273938448) (lf 7449436199) (lf 7449436199)) (node (lf 64327135043605) (lf 918834384642424884) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 1044957720908464176) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981059645553156100) (lf 954870333990141982) (lf 8707718976887310499876) (lf 10182981059645553156100)) (node (lf 12282388647) (lf 927847081589604380) (lf 12282388647) (lf 12282388647)) (node (lf 1826971) (lf 7822284278442500816950) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 8560036922513145774088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 417827) (lf 954870336271843392) (lf 8560090987698906873904) (lf 417827)) (node (lf 175926223011888) (lf 7084369466302363254814) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693605) (lf 9150485886046581620800) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 7231916387398939181068) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 8707628896098669903892) (lf 4630618117)) (node (lf 33538393350181) (lf 138546787024912) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980293) (lf 139649252048936) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623227781164) (lf 1062965519932293132) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 81000834017453136196747268) (lf 13086457872) (lf 882808891795603516) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 11274616860) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 900825483422728244) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 12617244732) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319063) (lf 11544059948) (lf 8560081975002093977638) (lf 1319063)) (node (lf 1581225) (lf 1008919572671741980) (lf 1581225) (lf 1581225)) (node (lf 6241755165) (lf 9150593966940080570422) (lf 6241755165) (lf 6241755165)) (node (lf 8523833451) (lf 8560145008904202862600) (lf 8523833451) (lf 8523833451))) (node (node (lf 8412490009117514285188) (lf 1008922871206674499) (lf 104465416306736) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 138549069316126) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 9150539929242110165056) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 8707745985290935238668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 8560145015501272629268) (lf 1006706695)) (node (lf 130303739125925) (lf 16107044880) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 9298167911833444024360) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167084) (lf 14161182740) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124955787) (lf 92369915805724) (lf 6936723459416915230756) (lf 113810124955787)) (node (lf 132503030833321) (lf 1008900880973791260) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 1117004865827602484) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 16376291444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86871821664394) (lf 138549404860468) (lf 127554489745446) (lf 86871821664394)) (node (lf 12886450348) (lf 7084306415907579953182) (lf 12886450348) (lf 12886450348)) (node (lf 1843297) (lf 131954818023496) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 8707529812508821061644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241189) (lf 100059182235664) (lf 129754318340146) (lf 57727112241189)) (node (lf 5302198343) (lf 9371846796239801221150) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 8855446071655795523656) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 10738581518) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3285391) (lf 1062939682751217700) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 1008918473160097808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101173961) (lf 109962706092076) (lf 15101173961) (lf 15101173961)) (node (lf 132507192058063) (lf 1004407181514620964) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225005488064790536) (lf 123158389325852) (lf 8707655926492527198244) (lf 1225005488064790536)) (node (lf 33538661834773) (lf 864791188308672540) (lf 33538661834773) (lf 33538661834773)) (node (lf 761931) (lf 1135039055815114804) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 846764700003172360) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014166282391) (lf 14228676692) (lf 8707709972986590625834) (lf 105014166282391)) (node (lf 106115691372703) (lf 8855211861385427648542) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 123159530176596) (lf 1990887) (lf 1990887)) (node (lf 140204578889919) (lf 6567779557548658819084) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11342766217) (lf 900806791724777488) (lf 134153036005436) (lf 11342766217)) (node (lf 12101532535098123517960) (lf 9298167906335885885470) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905372803241) (lf 8855392031758801862734) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 9002893891570336563214) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 7010501419716539875348) (lf 1335435)) (node (lf 128654337392778) (lf 927836086473162768) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772278987) (lf 1144006672784982056) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1004399483054063624) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 882802294725836848) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 819741997224149020) (lf 4228177935) (lf 4228177935)) (node (lf 134704470204565) (lf 1135007169977434164) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792527921200) (lf 14966718512) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 2080563219) (lf 1135014319085289502) (lf 107763145932836) (lf 2080563219)) (node (lf 12819292311) (lf 1116998268757737500) (lf 12819292311) (lf 12819292311)) (node (lf 2056395) (lf 9371810780636921724982) (lf 2056395) (lf 2056395)) (node (lf 1693419988264484952) (lf 7010528434717234380808) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1466531) (lf 1116999922857476160) (lf 7010609521500759752752) (lf 1466531)) (node (lf 12953575585) (lf 8264961087021922041886) (lf 12953575585) (lf 12953575585)) (node (lf 15906709733) (lf 8855355995265201438784) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 6936777489418304241676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 7010555462912068419604) (lf 9463472261)) (node (lf 59927477755949) (lf 900819985864507408) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738501) (lf 7822284270745919422504) (lf 14832738501) (lf 14832738501)) (node (lf 130307900154029) (lf 950340894765252622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 94567463469188) (lf 100066497314832) (lf 12617777212) (lf 94567463469188)) (node (lf 35737416605737) (lf 927833887449874460) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 1008911876090232884) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 14966833214) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220745) (lf 1135014320024813612) (lf 97867675353126) (lf 1220745)) (node (lf 136352328237224) (lf 1117009263874179100) (lf 136352328237224) (lf 136352328237224)) (node (lf 16980386013) (lf 9372080996614564446262) (lf 16980386013) (lf 16980386013)) (node (lf 17114816755) (lf 8781695088973470040072) (lf 17114816755) (lf 17114816755))) (node (node (lf 3691323431) (lf 1135023667417153620) (lf 127555160834096) (lf 3691323431)) (node (lf 117111747322053) (lf 7600923336363444011038) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 9150593972437638709312) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 9003074034455920082956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 127553281785876) (lf 9597689991)) (node (lf 103915728511141) (lf 900825483422728208) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 11543150636) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007367613317292) (lf 122606956314666) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113259295359110) (lf 107214597963804) (lf 9002758795676143108132) (lf 113259295359110)) (node (lf 131953275011240) (lf 1144008871808172060) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510288969) (lf 1080977167783411764) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 76974940848136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164998020038606868) (lf 13087719478) (lf 6936768498711723900970) (lf 10478164998020038606868)) (node (lf 138551351550124) (lf 8855193846986918133790) (lf 138551351550124) (lf 138551351550124)) (node (lf 193520556818520) (lf 116561923440716) (lf 193520556818520) (lf 193520556818520)) (node (lf 1139548161054703836) (lf 765699906978791436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786647049) (lf 112155286536208) (lf 8781505966376422457404) (lf 26940786647049)) (node (lf 15503843527) (lf 9371864810638310735902) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 9372062992111659581512) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359023) (lf 6936723447322287325198) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13490004103) (lf 3457393) (lf 792724804620124198) (lf 13490004103)) (node (lf 3288686631) (lf 1117005965339246608) (lf 3288686631) (lf 3288686631)) (node (lf 1080987069697327304) (lf 131952938975276) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9372026984762366017742) (lf 1004399485067329574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422740499) (lf 136352529055772) (lf 7010564478907416199204) (lf 3422740499)) (node (lf 64324987412501) (lf 12885426204) (lf 64324987412501) (lf 64324987412501)) (node (lf 679963) (lf 105565330604086) (lf 679963) (lf 679963)) (node (lf 16712130803) (lf 6125057697579801018376) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843104918) (lf 16107724912) (lf 7231979454286396899370) (lf 8191210140627843104918)) (node (lf 105565935550622) (lf 10603626526) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925315) (lf 139652204838996) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 9002749775282748817420) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 97318121808009) (lf 1134993975837704208) (lf 127556100358206) (lf 97318121808009)) (node (lf 13490512009) (lf 9372026940224896368670) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063144) (lf 9298276019115222040654) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506497) (lf 134149948997646) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 801728704534691860) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 918826688060915728) (lf 130855037943876) (lf 11879653513)) (node (lf 128106595131529) (lf 9150359772062875484200) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 9150666041026793046100) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3375481) (lf 801734202898137130) (lf 1006739467)) (node (lf 3288653839) (lf 1080987063388209168) (lf 3288653839) (lf 3288653839)) (node (lf 131956429390024) (lf 9150485875051465343020) (lf 131956429390024) (lf 131956429390024)) (node (lf 1144045712696983758) (lf 14161362986) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013756563) (lf 819744752982736926) (lf 7010609514903689986084) (lf 12013756563)) (node (lf 11363716799950764670996) (lf 15033171996) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827037) (lf 123157516910646) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 8560027915313891016712) (lf 16577880247) (lf 16577880247))) (node (node (lf 15100813471) (lf 16912769148) (lf 107763548586026) (lf 15100813471)) (node (lf 139650796011678) (lf 954849988058710046) (lf 139650796011678) (lf 139650796011678)) (node (lf 8929278100447367282850) (lf 136355548954736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 7010528436916257636364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3440975) (lf 6494001592850987663380) (lf 1089541)) (node (lf 59926672416811) (lf 105557411659792) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 9371765736944066543656) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 116009215295500) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957921293) (lf 3359103) (lf 11812470832) (lf 24740957921293)) (node (lf 1450033) (lf 927828389891653660) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 13825065012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 14966734898) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237127) (lf 13087604776) (lf 129753378816036) (lf 1237127)) (node (lf 9076653868811560468630) (lf 1144024264971190300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 9298077847537477845046) (lf 6510321741) (lf 6510321741)) (node (lf 16712114393) (lf 7010564463514253410312) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274378863047984037892) (lf 1008918479804039244) (lf 9002857881465015205936) (lf 88255274378863047984037892)) (node (lf 12953460897) (lf 109961766567966) (lf 12953460897) (lf 12953460897)) (node (lf 15906676933) (lf 8265069192104676802624) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 7231970430594467725324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 6936777493816350752788) (lf 11074117765)) (node (lf 59927477723149) (lf 1144014369366392848) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 7822320299542938452008) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 1098994317085540366) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112161729912964) (lf 131954482479120) (lf 1071984265401319528) (lf 112161729912964)) (node (lf 62125695672337) (lf 1134999473395925020) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023635) (lf 918844280247222324) (lf 2023635) (lf 2023635)) (node (lf 66528306159669) (lf 1099005866588143720) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 972865490509791368) (lf 123151745187875) (lf 103365233573926) (lf 972865490509791368)) (node (lf 35738221912093) (lf 1117024657037197340) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 123158187999296) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 7231763265011608305676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035927981128999074) (lf 1144037461594194016) (lf 9002857882564526833714) (lf 1035927981128999074)) (node (lf 125908377182341) (lf 9298023791147809767454) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 9298276011418640646208) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 81373390077966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 765702107344224292) (lf 11208417415)) (node (lf 130304007577741) (lf 1116998268757737488) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 1080958476085526572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735147) (lf 134154579869812) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175854093) (lf 109964249595932) (lf 7010528450110397169700) (lf 26939175854093)) (node (lf 92487031301390908245950482) (lf 112155286732828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711885013) (lf 1135023662652096564) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461982863588) (lf 6051198663690790535176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10551960965571011592206) (lf 1144021519950659638) (lf 96768432144426) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 6715389548831227346974) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 139651667968076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139544861982818492) (lf 1044923083876270092) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 97318121824421) (lf 138546786828304) (lf 8707908141265799938108) (lf 97318121824421)) (node (lf 40136939708425) (lf 9371873817837565493278) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 9150539935839179931724) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162419) (lf 96766553096206) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1098966279941685268) (lf 1335429)) (node (lf 8560081976655523119240) (lf 1134999473395925008) (lf 130857722298476) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 918826688061014056) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9298276029010826690656) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3473785) (lf 1044928582776586282) (lf 9597722763)) (node (lf 7449485327) (lf 1144046255204073488) (lf 7449485327) (lf 7449485327)) (node (lf 1990867) (lf 9150666019036560490540) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 950363986791481392) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465157) (lf 918823944785068062) (lf 9002857874867945439268) (lf 29139004465157)) (node (lf 11437512784544503578646) (lf 17046683676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 139650191573046) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 6567788562548890320904) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 303139) (lf 900827140743299136) (lf 130853293113386) (lf 303139)) (node (lf 175926223028284) (lf 1134993975837884446) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 139654620758136) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 93467883945996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 91269397528596) (lf 4630585349)) (node (lf 33538124898317) (lf 123151745187856) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124496039062568972) (lf 123156577386536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623630630956) (lf 1004399483322499084) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 1098976176351641650) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 1144001175226662940) (lf 7583703085) (lf 7583703085)) (node (lf 680007) (lf 16643981364) (lf 680007) (lf 680007)) (node (lf 16175177905) (lf 1098994320172548156) (lf 16175177905) (lf 16175177905))) (node (node (lf 12282224791) (lf 1008913530189774888) (lf 6567833615037838524454) (lf 12282224791)) (node (lf 1499305) (lf 1117004865827602460) (lf 1499305) (lf 1499305)) (node (lf 8389369941) (lf 9298086854736732602422) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 9002857859474782650376) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905692598437) (lf 1135019269370642508) (lf 8707718983484380266544) (lf 125905692598437)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9371873836529263165504) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 8707718963693170966540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8707709960891962720276) (lf 13221798021)) (node (lf 130304007577771) (lf 13825064976) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 9371873823335123632168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 950362885400789012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789811215) (lf 139651063988240) (lf 16375873652) (lf 43432789811215)) (node (lf 62126769446929) (lf 900814488306286620) (lf 62126769446929) (lf 62126769446929)) (node (lf 1630359) (lf 927853678659469364) (lf 1630359) (lf 1630359)) (node (lf 66528305913909) (lf 15839420524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404098780955983101962) (lf 131952334995508) (lf 104464745218086) (lf 10404098780955983101962)) (node (lf 68723570810909) (lf 756691602306826270) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 139650862661696) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 6493920523659648335884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1384489) (lf 86863432089616) (lf 104465550524466) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8855337962174994251806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 9371873840927309676616) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 846764700405825550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3162479) (lf 855774099891798052) (lf 40134926016521)) (node (lf 130304812884109) (lf 1117002666804314128) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101190345) (lf 7600878308063751618604) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735787) (lf 950356289404665892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035244958226898321416) (lf 116559171977244) (lf 6936768495413189017636) (lf 10035244958226898321416)) (node (lf 1089971177395601554) (lf 138546787024924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 1135030259721961524) (lf 16711885001) (lf 16711885001)) (node (lf 1135043461982748884) (lf 747685508200841224) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86441664369572064459407374) (lf 13691543628) (lf 97867943788586) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 136353267253326) (lf 1876163) (lf 1876163)) (node (lf 14093884496544365527102) (lf 10738565132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879653543) (lf 819741997224149008) (lf 9003074060844199149628) (lf 11879653543)) (node (lf 12101460469257547055112) (lf 9298113863140357341214) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835899561) (lf 9298276018015710412876) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 8781496933888400261134) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 6493992585651732906004) (lf 1335431)) (node (lf 128654404575394) (lf 11543085072) (lf 128654404575394) (lf 128654404575394)) (node (lf 13893214411) (lf 1080956277062271016) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 9372081032898448162936) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 3219847) (lf 801737501433020464) (lf 11476787339)) (node (lf 4228210703) (lf 756691601501437980) (lf 4228210703) (lf 4228210703)) (node (lf 102762974726248130400632900) (lf 954863182198259764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 1062965522348212272) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408787) (lf 1080953531370700830) (lf 8781505953182282924068) (lf 14295408787)) (node (lf 12282388631) (lf 954868679756480540) (lf 12282388631) (lf 12282388631)) (node (lf 1728715) (lf 8265006136212335362102) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583272) (lf 8781397851398063046664) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351843) (lf 1008911880586788928) (lf 8707664940288851722288) (lf 1351843)) (node (lf 12953575613) (lf 7379517371482252951582) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 9298059838636526469184) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 8707655913298387664908) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 93468420816916) (lf 2483200005)) (node (lf 26941055082509) (lf 139646432870416) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 7379562412976084877352) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 1098994316951322636) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000834017453136398098436) (lf 89620801110032) (lf 1062952876890751036) (lf 81000834017453136398098436)) (node (lf 4362477585) (lf 864783491727163420) (lf 4362477585) (lf 4362477585)) (node (lf 581655) (lf 918839882200645684) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 14966816828) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237129) (lf 13087637548) (lf 96768163708966) (lf 1237129)) (node (lf 16711688361) (lf 1144027563506122780) (lf 16711688361) (lf 16711688361)) (node (lf 8389369885) (lf 9298167919530025418806) (lf 8389369885) (lf 8389369885)) (node (lf 17114833147) (lf 8781505937789120135176) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 8707746005082144538672) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 139648580960286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 9298113881832055013440) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 107761535320076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 9002866873271107174420) (lf 2617319431)) (node (lf 103915460059277) (lf 16643981328) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879339945998) (lf 9371954888128416448552) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855504637150434525356) (lf 14966489108) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955783) (lf 107213926793244) (lf 7010510435711887654948) (lf 113810124955783)) (node (lf 132504104607917) (lf 1080958476085461020) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 1135019264605519924) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 16376389748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537050976269) (lf 138551552344116) (lf 129753513033766) (lf 33537050976269)) (node (lf 16913006781) (lf 7379454321087469649950) (lf 16913006781) (lf 16913006781)) (node (lf 1585320401457348696) (lf 136352864600136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527037) (lf 81373255860236) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26940786663433) (lf 229392) (lf 130853829984306) (lf 26940786663433)) (node (lf 13893181639) (lf 8855355976573503766558) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 9150666034429723279432) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 6936714440123032567822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300038) (lf 3375473) (lf 1098968479770247204) (lf 9740205152083120300038)) (node (lf 8707709976289488486540) (lf 1117004865827602448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174915785) (lf 112161729380396) (lf 16174915785) (lf 16174915785)) (node (lf 140203907735759) (lf 1044957720103157796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 131952334995484) (lf 9002803831672416895012) (lf 1204243)) (node (lf 64325524299827) (lf 954863182198259740) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007709) (lf 1144046255204073524) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 855771899257929736) (lf 8523800691) (lf 8523800691))) (node (node (lf 105014166282383) (lf 15033720928) (lf 8781496949281563050026) (lf 105014166282383)) (node (lf 140200686117047) (lf 9150359766565317345310) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892547) (lf 131955623329876) (lf 1892547) (lf 1892547)) (node (lf 140204578824383) (lf 6936714439023520940044) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15637749927) (lf 927828389891653648) (lf 8781532989073698357310) (lf 15637749927)) (node (lf 13490512069) (lf 9371954882630858309662) (lf 13490512069) (lf 13490512069)) (node (lf 132506789159081) (lf 9150539936938691559502) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 127552879132686) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 8560027921910960783380) (lf 1597579)) (node (lf 1417261) (lf 1080958476085461008) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 100066832859176) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1098994316682887176) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3441021) (lf 1044931881311469616) (lf 1155085)) (node (lf 7449600039) (lf 10603446300) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406084) (lf 1144014369366392884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 950362887414054962) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563207) (lf 1144003926154002462) (lf 8707908128071660404772) (lf 2080563207)) (node (lf 16577454263) (lf 1144019866924613660) (lf 16577454263) (lf 16577454263)) (node (lf 2056347) (lf 7600959378354602573878) (lf 2056347) (lf 2056347)) (node (lf 1693419988130267224) (lf 6936768480020026228744) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 7231970450385677025328) (lf 1351717)) (node (lf 106115691323553) (lf 9150404802561591132190) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 9150503900445091135552) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7010564465713276665868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 8560081965106489327636) (lf 10000343173)) (node (lf 59926672416781) (lf 927841584031383568) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 8265006128515753967656) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 950349690858405902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112159649513604) (lf 107214597963792) (lf 1062953976402378814) (lf 112159649513604)) (node (lf 26941055115281) (lf 954855485616750620) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777863) (lf 1080969471201902644) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 1098994320709419076) (lf 16846315699) (lf 16846315699))) (node (node (lf 1777813) (lf 1335348) (lf 7010609516003201613862) (lf 1777813)) (node (lf 1548349) (lf 1135023662652096540) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 109964048269376) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 127552476479496) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811120682653817520134) (lf 1117015865977405536) (lf 9003074054247129382960) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 7822284265248361283614) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 9298167925027583557696) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 129752305074196) (lf 11208302727)) (node (lf 97318390243469) (lf 918839882200645648) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 918828887084269612) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 122607358967856) (lf 1957999) (lf 1957999))) (node (node (lf 113260302033034) (lf 1335324) (lf 91270471270436) (lf 113260302033034)) (node (lf 131954281685164) (lf 100059182432284) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120967257) (lf 1117005965339246644) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 720654014831771656) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020038606860) (lf 878307492667850806) (lf 7010555475006696325162) (lf 10478164998020038606860)) (node (lf 1564735) (lf 9150341752166807830558) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 123158993305676) (lf 15101304993) (lf 15101304993)) (node (lf 1139548161054703804) (lf 792721504743063564) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57727649128485) (lf 113254932381712) (lf 104466221613116) (lf 57727649128485)) (node (lf 13893165191) (lf 7822347315643144585246) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 9372081006510169096264) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 7010510423617259749390) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490004101) (lf 3482023) (lf 801732003874881574) (lf 13490004101)) (node (lf 4228259883) (lf 1135020364117164048) (lf 4228259883) (lf 4228259883)) (node (lf 123159128408264) (lf 136350985551916) (lf 123159128408264) (lf 123159128408264)) (node (lf 1144046262788374758) (lf 1044957720237375526) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403094675) (lf 138551552344092) (lf 8560090981101837107236) (lf 10403094675)) (node (lf 33538661720085) (lf 13422362652) (lf 33538661720085) (lf 33538661720085)) (node (lf 1007691) (lf 109963377180726) (lf 1007691) (lf 1007691)) (node (lf 17114800375) (lf 6493992579054663139336) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104910) (lf 16643981347) (lf 8560145027595900534826) (lf 8191210140627843104910)) (node (lf 139650863194294) (lf 864777994169122846) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 90169349013516) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 128104984289445) (lf 1144001175226662928) (lf 129755123646526) (lf 128104984289445)) (node (lf 128106595147913) (lf 9298275992726942973982) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 9372062995410194464846) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 738678309751390228) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 846764700808478740) (lf 1106053)) (node (lf 15637815465) (lf 1008898681950502928) (lf 129757942218856) (lf 15637815465)) (node (lf 15638143177) (lf 819747494782468136) (lf 15638143177) (lf 15638143177)) (node (lf 7315742795) (lf 9298239993616737894484) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812045835) (lf 3408249) (lf 846770199171924010) (lf 1812045835)) (node (lf 7449485351) (lf 1117015860944044048) (lf 7449485351) (lf 7449485351)) (node (lf 696403) (lf 7600977387255553949740) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 14966669354) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 8560136017098110894116) (lf 7748434236364146507923)) (node (lf 1499191) (lf 16107044892) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 131953610063926) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 8781388844198808289288) (lf 17114783975) (lf 17114783975))) (node (node (lf 123708011454623) (lf 16913031292) (lf 127554758180906) (lf 123708011454623)) (node (lf 1581121) (lf 1008893184392462366) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 138554572243056) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 7231889365801174908940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3457359) (lf 6567788569145960087572) (lf 872488965)) (node (lf 33538124898341) (lf 109955995041808) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551661581) (lf 105564391079976) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 122606285062156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143965709) (lf 3383707) (lf 846774597218435122) (lf 42333143965709)) (node (lf 3288703017) (lf 954849988058529820) (lf 3288703017) (lf 3288703017)) (node (lf 729159) (lf 14227767348) (lf 729159) (lf 729159)) (node (lf 16175194289) (lf 1004407183125233724) (lf 16175194289) (lf 16175194289))) (node (node (lf 1499287) (lf 864783498371137576) (lf 130852890460196) (lf 1499287)) (node (lf 12953510057) (lf 954875276826345500) (lf 12953510057) (lf 12953510057)) (node (lf 8389402717) (lf 9371864823832450269238) (lf 8389402717) (lf 8389402717)) (node (lf 16712016089) (lf 8560090965708674318344) (lf 16712016089) (lf 16712016089))) (node (node (lf 88255274414891845003001860) (lf 1080976073842098252) (lf 103365904662576) (lf 88255274414891845003001860)) (node (lf 869299194305052832) (lf 112160789856286) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906676901) (lf 8855365002464456196160) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 8707709956493916209164) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 7010564470111323176980) (lf 13221601413)) (node (lf 97318390292645) (lf 12885426192) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 8265042157312772997160) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 14161133582) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 136350381572112) (lf 15570567272) (lf 1171471)) (node (lf 35737416572945) (lf 1144006672784883740) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728663) (lf 954873077803057204) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 15570985064) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 123156241842228) (lf 8560145025396877279270) (lf 1269787)) (node (lf 68723839311901) (lf 1144046255204073500) (lf 68723839311901) (lf 68723839311901)) (node (lf 1040479) (lf 131954281152576) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675216444) (lf 78074720927756) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035920284480454790) (lf 1117024662070427760) (lf 103366038880306) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 9371810767442782191646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 9372081002112122585152) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 738678309348737038) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 792723705108496420) (lf 13356032135)) (node (lf 103915460010125) (lf 1135012667535654928) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214409) (lf 1116987273641361452) (lf 13893214409) (lf 13893214409)) (node (lf 8523735143) (lf 1826976) (lf 8523735143) (lf 8523735143))) (node (node (lf 26939175854089) (lf 112161125400604) (lf 8707628904894762926116) (lf 26939175854089)) (node (lf 11289920812058490978322) (lf 113254932578332) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777877) (lf 1144030862041055284) (lf 1777877) (lf 1777877)) (node (lf 1135043461982863572) (lf 7010429355525432049672) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10551960982613777399830) (lf 12886237248) (lf 6936777505910978658346) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 94568603549726) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 116562057658446) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 1062937482385784844) (lf 2089087) (lf 2089087))) (node (node (lf 11342766245) (lf 139646432673808) (lf 8781695117560772362300) (lf 11342766245)) (node (lf 57729259986953) (lf 8265096195010743402526) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 9298167931624653324364) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 97866064740366) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 10738630676) (lf 1597573)) (node (lf 1400875) (lf 1144006672784883728) (lf 134156257230956) (lf 1400875)) (node (lf 8560262138234951729288) (lf 927833887449972776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 9298276037806919712880) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3506553) (lf 1062942981286101034) (lf 10403029131)) (node (lf 4228210727) (lf 1135043453861691408) (lf 4228210727) (lf 4228210727)) (node (lf 1728659) (lf 12214255668) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1004407182319927344) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 103365099356196) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 900825483422728220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 7527136373262611120182) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 6936723444023752441864) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 918839888039215168) (lf 134151828045866) (lf 319523)) (node (lf 1441187619047702576) (lf 1144001175226843166) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 139654889193596) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 6936768482219049484300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 6494019607249497178132) (lf 1409392645)) (node (lf 59927477723179) (lf 131948911951888) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285601153036) (lf 136350717116456) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 950357387305697292) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 11946688562) (lf 81000833945388945089052676)) (node (lf 4362477609) (lf 92362466721820) (lf 4362477609) (lf 4362477609)) (node (lf 974931) (lf 16912449588) (lf 974931) (lf 974931)) (node (lf 16175145137) (lf 12617146428) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805764245) (lf 1080971124227833896) (lf 6936768496512700645414) (lf 10805764245)) (node (lf 16711606441) (lf 1135019264605519900) (lf 16711606441) (lf 16711606441)) (node (lf 6241820701) (lf 8265096208204882935862) (lf 6241820701) (lf 6241820701)) (node (lf 8389615723) (lf 103363220307976) (lf 8389615723) (lf 8389615723))) (node (node (lf 774711505958748292) (lf 1008919577168183374) (lf 8781505959779352690736) (lf 774711505958748292)) (node (lf 1663171) (lf 131951999451166) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 8265096213702441074752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293467) (lf 9002866868873060663308) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 9002857866071852417044) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 14227767312) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 8265096200508301541416) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 950367283447365652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301739535) (lf 89620801110044) (lf 6494001601647080685604) (lf 5301739535)) (node (lf 91882494649641645356941328) (lf 918828887084204060) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 2023575) (lf 1008918473160097844) (lf 2023575) (lf 2023575)) (node (lf 68727329169461) (lf 15839518828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 136350381572148) (lf 8781695105466144456742) (lf 10671579283)) (node (lf 68723570745373) (lf 6715371534432717832222) (lf 68723570745373) (lf 68723570745373)) (node (lf 2089183) (lf 116561655005256) (lf 2089183) (lf 2089183)) (node (lf 139105067245757) (lf 6936642381429482881036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26940786663461) (lf 92361661317136) (lf 107764085456946) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 9150485867354883948574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 9150539933640156676168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 855771899660582926) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061023700435124228) (lf 3211631) (lf 882795697656070180) (lf 9740061023700435124228)) (node (lf 6936768500368374268044) (lf 1135017065582231568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174932169) (lf 9371765739143089799212) (lf 16174932169) (lf 16174932169)) (node (lf 132507192090831) (lf 1004399484933111844) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225005488064806924) (lf 116561319460892) (lf 7010555471708161441828) (lf 1225005488064806924)) (node (lf 133052920774802) (lf 139646432870428) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777865) (lf 1144037459110920244) (lf 1777865) (lf 1777865)) (node (lf 2023543) (lf 765699906710355976) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615247) (lf 13691805772) (lf 7010609518202224869418) (lf 88521357615247)) (node (lf 69823216672799) (lf 7600833264370896437278) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 138552290541646) (lf 1876131) (lf 1876131)) (node (lf 14093884494345342271550) (lf 6272631652368769122316) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 97318121824393) (lf 10603446288) (lf 129754989428796) (lf 97318121824393)) (node (lf 12101532526851584983048) (lf 9371900839435329765406) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 128108474212521) (lf 9372062994310682837068) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506487) (lf 103363622961166) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 6567779561946705330196) (lf 1597575)) (node (lf 1053936882281627786) (lf 900814488306286608) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 1116985074618105896) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1004392885984198664) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3375485) (lf 846773497706807344) (lf 11476885643)) (node (lf 7449600043) (lf 774706000279355420) (lf 7449600043) (lf 7449600043)) (node (lf 102762089264516544363790356) (lf 1008906378532012084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171696) (lf 1098994319367241776) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408773) (lf 1080971123556745246) (lf 9002866882067200196644) (lf 14295408773)) (node (lf 16577388723) (lf 1008911876090232860) (lf 16577388723) (lf 16577388723)) (node (lf 2056403) (lf 9150449851752004452406) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583256) (lf 9002758780282980319240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 9002812845468741419056) (lf 1368227)) (node (lf 106115691421873) (lf 7527091324072197799966) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564517) (lf 7600977398250670227520) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 9002803818478277361676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 6567833605142233874452) (lf 4630683653)) (node (lf 59926672416805) (lf 12214255632) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 7527136365566029725736) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 14161117196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 10939170832) (lf 1071960076145508412) (lf 112711552835723)) (node (lf 7583834161) (lf 900812289282998300) (lf 7583834161) (lf 7583834161)) (node (lf 974871) (lf 927847081589604404) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 1044957721847988286) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805747849) (lf 918841537910636588) (lf 6936777503711955402790) (lf 10805747849)) (node (lf 2040001) (lf 1008922871206674460) (lf 2040001) (lf 2040001)) (node (lf 15101305045) (lf 9371954895824997842998) (lf 15101305045) (lf 15101305045)) (node (lf 16980599027) (lf 9002866866674037407752) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026915284114751620) (lf 1080980471888609364) (lf 107763951239216) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 7379562407478526738462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 9371900858127027437632) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 127552744914956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 104463537258516) (lf 4764803079)) (node (lf 130304812884139) (lf 16912449552) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 9150666016837537234984) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368015970476) (lf 116009483894820) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86871016292486) (lf 13086654492) (lf 8560036937906308562980) (lf 86871016292486)) (node (lf 132504104607913) (lf 1116987273641295900) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973385289) (lf 1144026463994478644) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 5239505895649074839560) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478020865789331144716) (lf 139648916504628) (lf 134151559610406) (lf 10478020865789331144716)) (node (lf 138551351550124) (lf 7822176178857304195102) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457348696) (lf 138551887888456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664395965) (lf 738678309214519308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727649128487) (lf 105557411463184) (lf 134152364916786) (lf 57727649128487)) (node (lf 15503794375) (lf 9150503881753393463326) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 9372026963314640552008) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457321) (lf 7010501416418004992014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152083120300036) (lf 3408241) (lf 11007164452) (lf 9740205152083120300036)) (node (lf 8707709974640019669132) (lf 1135019264605519888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079629) (lf 116559775957036) (lf 16175079629) (lf 16175079629)) (node (lf 140203773485263) (lf 14161313828) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 131954482479132) (lf 96768029491236) (lf 3422724115)) (node (lf 29140480991253) (lf 1135007169977434140) (lf 29140480991253) (lf 29140480991253)) (node (lf 761883) (lf 1135043453861691444) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 1044923083607834632) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031887) (lf 15033983072) (lf 9002857878166480322602) (lf 105014032031887)) (node (lf 140200686117023) (lf 9371720695450234617886) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892515) (lf 136353669906516) (lf 1892515) (lf 1892515)) (node (lf 140204310388927) (lf 7010501415318493364236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104447402121) (lf 1080950779503951888) (lf 107764890763326) (lf 128104447402121)) (node (lf 128106595147973) (lf 9150666011339979096094) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 9298113889528636407886) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440961) (lf 129751902421006) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 8707601874500905631764) (lf 1335443)) (node (lf 26941055131685) (lf 1135001672419213328) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 7084369471799921393704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 14161084424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559947) (lf 3473789) (lf 1062946279820984368) (lf 15944059559947)) (node (lf 7449403407) (lf 864777994168942620) (lf 7449403407) (lf 7449403407)) (node (lf 8117540287063797563540) (lf 12885426228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194349) (lf 950367285460631602) (lf 16175194349) (lf 16175194349))) (node (node (lf 3691241495) (lf 1144021518340046878) (lf 8781695104366632828964) (lf 3691241495)) (node (lf 12282290327) (lf 954873077803057180) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956932425629850) (lf 9298059833138968330294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130805) (lf 7010555456314998652936) (lf 16712130805) (lf 16712130805))) (node (node (lf 29140078370853) (lf 1144021520621748288) (lf 8560136023695180660784) (lf 29140078370853)) (node (lf 12953559217) (lf 9297978755151535980574) (lf 12953559217) (lf 12953559217)) (node (lf 15638241477) (lf 9298077853035035983936) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 8707664920497642422284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 8707655917696434176020) (lf 11074084997)) (node (lf 33538124849165) (lf 1008906378532012048) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 8855301938875533361192) (lf 13758931085) (lf 13758931085)) (node (lf 132507057823949) (lf 950357387439915022) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891447050372) (lf 1597456) (lf 1098982773421408318) (lf 918828891447050372)) (node (lf 62125695672361) (lf 1008898681950502940) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023641) (lf 1116998268757737524) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 14161576004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319049) (lf 1597492) (lf 8560136018197622521894) (lf 1319049)) (node (lf 35738221977645) (lf 1080987063388209180) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980353237) (lf 112163071557696) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701))) (node (node (lf 127005875314855) (lf 1135030259721961507) (lf 129754184122416) (lf 127005875314855)) (node (lf 117111478853765) (lf 8265006123018195828766) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 9371954901322555981888) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 130851279847436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 130851816718356) (lf 13355786375)) (node (lf 130304007577765) (lf 927847081589604368) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 927836086473228332) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574799) (lf 116010423418930) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113260302033030) (lf 1597468) (lf 6494019616045590200356) (lf 113260302033030)) (node (lf 131954281685160) (lf 426012) (lf 131954281685160) (lf 131954281685160)) (node (lf 8120901705) (lf 1135020364117164084) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 7010402333927667777544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663780156267462668) (lf 1135007172595253302) (lf 7231916403891613597738) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 9297915704756752678942) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764448) (lf 131955086458956) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054572732) (lf 846764700271607820) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57727112224777) (lf 123151744991248) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 15503777927) (lf 8855364983772758523934) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803303) (lf 8855365009061525962828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 9002758783581515202574) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13490266249) (lf 3506545) (lf 855775199403425830) (lf 13490266249)) (node (lf 3288686607) (lf 1144027563506122768) (lf 3288686607) (lf 3288686607)) (node (lf 131955221430472) (lf 138550008840236) (lf 131955221430472) (lf 131955221430472)) (node (lf 1080995317913796814) (lf 14966636582) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 139651063988252) (lf 8707664933691781955620) (lf 12013707411)) (node (lf 64325524299813) (lf 13690830876) (lf 64325524299813) (lf 64325524299813)) (node (lf 614427) (lf 112162400469046) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 6567779555349635563528) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843072142) (lf 16644333688) (lf 8707718980185845383210) (lf 8191210140627843072142)) (node (lf 1144019871287656606) (lf 900806791724957726) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 136354475212896) (lf 1990851) (lf 1990851)) (node (lf 1148553160883421374) (lf 6494019602851450667020) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11342749833) (lf 92362466721808) (lf 130854635290686) (lf 11342749833)) (node (lf 15638012101) (lf 9372062969021915398174) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 8855446078252865290324) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 747685509006147604) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15529c6c53f09414d663f987fb114e21343de884b26b2059a9c5c3690a8e198415b838f0fe6229c3de88a502ce12dc3b753898cc21a62961c48925851f1e3ff87c6a70f0bfc881538591161fb29c1c6ff0df616129c0d23b26654bf697e8166a6ff1cb41a3932ca6fb1fcc3fd88a7109a1ef4425816709ee155a996c363265a4cd297cd2f911494dee3f9838aa6f3153c1bb817b0a3a1dea9a6d34d0f794dde230867ea6eb1cf439d8584a683123439d86be8f5b12243d647c58f8a4d041c75373891214f42505371891212829b7c3bb09394db62a188430ab14dae3fd930702d14da6244849ca6cf2134425536581fe0ba21abc34706ae42ea9b1c53b0ebd4c362f3930ca54716e42cd92a2a6c30ad41c4535f8a92032c0b5535d8cba1a629adc0c1014e3eaa9acc4ab0aad4d5e09c9050a6ab0adc1c853518dfa153c36a86db0e6a4d42989c48726254d4e1a190baa6a31de49a7c66d0ce21612921c34324854d262a39348a69b229c42153178a8e4c5a1b9c55106e64d2e096817aa693155c42188a7262f1ef44529316a63314d498c53318a964cc29a3d21d268b0e349a1c84b268321343fd533f86864bd298dd31b105d4cf6421933b914e229299cc5410c861d8299bc34725e94cd62a386f906c61daa990c10f26414cce2a386f906de1daa98cc36926314cc627285370abd4cbe3b5932d914a229c3f9838ca65719843b653298df20d8c98e53158a964c52993c2b7071d4c9644d8898a64722744188498901f226c40752438e8e490c90e4831911620c2990c52f263f121c26a8499249e487298ec5470e5a4bd43b588992637226c45453198a8e1cb497a889911361efc454931782ce12dc3b5531589d24c12989c4991062222c3da815aa62316e43bc530f8e8e155c921d24311314c3637e854f0bbe161439e866d0ef14c2e3608746a6131b5436d8584a60f21343e247b391361eca982c53b0abd4c0e38b93019096213444752ff86c2489c97ec38d25f71ef497cc8a70fe54bde2a786fd0ef54bd63968746a5e70524913815b25e31ef4977c8a70f614bb60a8817a834b00e40d252eb8a7a0eec24f52e9812249ba973c5c90b8e1342972c6190cf94b06384877aa543065c2e492a0a53f065c94f832109a21724960529f832e071419d86ff253d4b8e2bc857d020a0bba970c57d0ae201740e352df8086030a96ec09101754b6e2d4849b0dd94b662cd85faa5af167c1fb85fea5ab166c32a42198c26024412c82188fc31f843e552d3812e147a062c5a30ebd0306060800901894b4627684d0a4ff171430c927f03954b3e3098214a59b1aac2cd85bf03e217ea962c19b25894b2e2d486e4a59316fc0f89290a58f16e433e52c581fe49c23e7c7ab10e61f3a961c53709414b0603381c6a57f025410b52bd83361ae417648099082202295dc7d50f91112e21c844b0a3d4ae60f681c8a56f182431852b58b761612959c39905bd4ac61258218a55f0f6401152ad811202ca955c3a909260eda954c08501ca02b2953c4e309a14a96025849b02314a8e34e85fca543019c0e4529f8b921342929c04b24a52176441885c8f2f22543cb529d86ea19f294dc5a70ca54a66441886691030ea42ca849307711f960ca8049036d1e1e44987e48ecb1e1c440475d8eba142c3b243cf87560f3a94bc06709a14a562dc85fca52706540228267035d4a4603081c68fc322543f0528f838607140088571043521ae00981188f171e2c43547d591261f52946c195009a16b40da486390c618ba42bc5650f16215a231c3ad00c6118c2e183e08c23183c308851ea5171ae4372528183ca065494581b30ace15a4940528b800e00240e38571042d4a263098216a50f0eac02685ad07954a161d5804d0b5a0f323d6c4e509451e1e3c387ac8fb3224c3ec52838c261952940c1c724ff004410b479b90821e6a93ec79924f7220c4025279832a01342d681b2a4ef219c3e6c8830f9949d62c98035035149ce30e8099043149c635c82eea4df186410b465b8fb2224c43146578cae15a432d526d8f3e49ae45387bc990b16943ad40df89721f04445883a81bb037400880de950328c454086cf151d301660285d3190949a604c851ea4cf0254309821aa4cb1bc438d926387222d56444888b0fed180e3018b55179e17445e64b5b911a204e43e88128c07180c5ae85cf16b5180e2e985d517ed180630185670c0149862a5848909c21342782c1d7039e3c1292fc54b09d2157a201c091049602ea1fbc40307ee134292ec6190cfd496e30d8216a4b348cc0c0925782a2008a92ac3d707b2072a929c3ab093616a41e746158c2e185428f52518836147c30a8464a49f2114926c89b105d492e297849702b24926418888b0f69491e29481590aaa49163d992439136211284dc413085541be83781f9213520a67ab81f91eb91e363c68828896312dc258876aa4831af417746838c32086a340c6830ae21a0291fc709070148f63b5923b8f8a213445752398c3a147a91bc097043148d6304862ca46704a40a78180a46316742fc522f8c6e19242c2522d960a0d1463c522b859a48a605380eea44f15240a4921ea44b18e43258584a447132c25f922180fe103a90fc361243548762a184d50a46155a90dc11f02cd4866292842a8127023c049851ea42f03fc1765215831a0692909c0430179) (ReplayFast.packedGroup 6 0x1df62a7877c85df066c17742ed83360bb2174c19b05d10bae0cd82eaa42f066c90b417f8aa205fa0bcc55102f105ee2a8817a82fb15440be477b8a9e1dea3bfc54f0efd51c639a92f6a8df0dd49e553418e064d0210cc19904314b260cb92c8a4e706649395281848e4a02919c551246551b60908144830315440c0546b87ae1342a34c16509fe114aa33c6232191519627694638be21ca29d8d3b10e2d4fd624486e127e94c463839310a8c31b8436c934ea8bf1cd496046358c6a4ebaa2ec54d07aa1342a2dc36d05cd51662498e96a6471b3c99152998c5e201694c8804a8a31b3ca28545782924e02a2ac8a1103f213440f5323890e14d41a69322a8a720d4450480f87a6426c1f6880f10314ede2d085fca6471d1c08793228e334edc38c47bd914e1ef49ce54518a6a0d34a1345578a86155aa27c149273951363798716a89322643a353cf8de21cb429a834d0d924f3c3a35447910e1c4aa21c7290eb617343108694a8832d541c55317832a4c5a9d6d3ad243950d62e89434a7ff04249b853f38baa1c6a406c80d18e2300c63d82c905c20d4c62d8341234d4dae39c87370b0920369b584f1101920464458810a71b18f49ff536b901a31c41a9936b18b642ec09c938d20a2043c63b536b8682316a425c2af0fff15149b547bb8ffe1eea40ac33d0ebd20366388c03101a205442593f308f231e29f9d3f318f94ffe31a8584a7e7150c39a830b1086229c3de854f16ce489c635870927fe1dea425d41b18f231c440688150e6a4b046018c7d0a860c2c425884d0ff631ac636c2af14270d7c1c84815980611e463e8c790a860c2c425884d0ff64fcc640480d98e6510c6388c03288214eca0d847108ee205463e81490a92513438494471426487c3de88a7101a2852509cc6d2892284aa26c7352897153c3bc869f06a61d82a20cc03288231e29b5c0d126d5510e601944118e6300ca218c70a8930334643544398fa3204a2185d509be0da49329447858e2852452c8a70a8e22943b554458a964c12a21cc7928362d9aa20d4410e6a31cc26d854f0a8631f418585d51086212c453884d0f7a223c38d94390dde12dc635877b25820d745b3814902cd510663984db0a8631f4640830b0baa1bc4a1fd3010e3550f61a9875ea657151c9955349a69212ac254923ca877053c92b4c8780da321aa1cc6f30e3550de15881bb20f54b062a883792581125e2438496893b029c0ae43bd893a4dbc1de8654a78f15249e354358a920e443f987f7114e222c3de888902ce12dc38d54338f661fd23f6c7c111161fb49f654318c1a4ebaa17c5d12375321ea0580f11022222c3d1480d80da20343cf940b01e6029c6434c838ba21754641542d90421e7a9eec53327b950ae34d8889111621e2a14c4e527194c4e2979312a84f043c9895425821e056a3c2c00510821e12937c19924dd1286244853f09414ffe1ae93fea84704240ad521b8a920dbc90d539d8a924e72a10c13920852da63d987a0906b213441a481596ea2da460189e9058e20545b982e10ba246ec300847316da03040538f98902b11e4238847716d62dbc5b6806d2816029c40a80f30f531ffc3d44f1580c6036a783cf3b1e0e074c78a4821914e2082a0fc2c9058e2872a0cc5470de25062944c199251150761b693eca83714ec9dfc54b030a4efaa0cc6610d321dbca0bd33b10e9505639493412619504e3f587f2a823140427a815aa71b12249c645558a52150c20992290f3e1e94453887d1042212422984a70aa9503e25584a9061d503624384d9021e1b342978498a6df12249b752eb89124baaa05c5d509be01b41e983f0a813213ca03c7fd07255016157940386be0e22a00c54306164d0c9ea53ff855e4faa43dc87d10f54ff62a086430eb54fee37f85df0e514fe626887290be20f829fbc5410eb54fae2a193eaa7eb0ef424e53f3855e0d9c1c8538d8dba4e329f8c7f307214fbe2a08760a7db06ec18753eba75a0c2a9f4c2af07211f76456887d0fb94bf62a492fca7cf1bc43968367265d4f3e38b8899a79e22629f2c549056a032c9b5d36b071d48f62a3923ca7c74edc38b532f8a8e4cba9f0c72d27bf0d34364930ea7bb029c0ac53db882a147a9ecc11500454f5e36c8584a607137490e86cd26054f561a0838c85cf150c293872d05cd20be296882ea7a71ec40ae53d1821e14bc3669312a79f226c44353cd8f722134450482f8e5a1bc424384d90d8e20ba91ed23d02cd4f2e38493a58a9e4e929e4c4870d8e12629e3c167278b4bec1c853c38a964efa9e0c46101b94efe275855ea77b4be41c753bb856a0e4a9dcc4e726e54d2e2868505269520be24c882f106a226c42688871152228438987690d121d0a9dbd24d110d4ed63668716a7671bc498e530f8a861374293930e8fd7229c3f553b1a676221241cc8a7107212e29d7c7030e0e16129d6d34307214eae28093328943139c25047fd8ffe1ff29d4c2b507214e9e456882790fa209a9d2c7350ef54e8e1af838ca73f05242a4939ea743029c7b653818a920dbc9c0539f8a52155c42188a70f7a4e761b5921aa737029c7b3430b89ba14a42ab42e78ed64cf42ab40fb86160c3c07d82e6a733137c9cbc5cf0e354e562a3837126554e4e2df85fca72318d439c875aa62f16840d852ef82b64bbc98b53818e5a4e0490d538f89b6)) (q (ReplayFast.packedGroup 6 0x19e433b8584aaf34dc49b4875b022e55de2d283ca912b0ecc0878894aaeb1de43bd865d06ba558c22b557382a2034c0bc521b8292486aa82c65f0e5a4ceca82876d018e0d740bf55718292059aab7c0a70c463e9a5adc3eb16b61c4aab6c3e109a155ae06694b0a94314ac84d94a1092955a6053956787663d8aab2c83d0e35558e41587c702d15586367810f069a413aaafc05b01b555763d8926b10425436a868164aab748a4345842eaab3032c0b45557a4d605a2aaac59d2462554e2b986e4aaa31364a28554f8e6a14fc273937128c21de42678635028a082c10286b088331064226554daa66552e9228556aa93223caa3d3670aad551635b86e4aa871ea44515541811a02eaa9fc83d0e2d54f62de9230aa7753ec422548f8f664c94a4755398a7a4dcc24f86c107624cdaa9bc4fd085d54d641e8811266d53a631194e9085154ce0a4815aaa634d9c2ac552f8cea1de231ac63d0c6954b625f84cf028954ae02383c8aa530f4c95855278a4613541d9949caa4b01840e555238baa50e2a90c0cf08a5218e2b28862aa3f4d342ab551d8e6a546e37e8778aa33115c0738698aa2f1be4a4955158bda16129aec0c701ce4d7423246ed87a61bb2a89c5ad079d54463799302aa1f209c424550d896a114aa85c65f08ae115425a950989fe0592a83c3d50901541699d88210e5a197c3b484b308ad540e3068654a4b3138492c550187621b049b454ff8f660562a7ec53924bd53ee05394d2a9f30de40bd54f7876210aaa7ac5b90cfd53ce9f18498a9e3011c1e554efa49a1262a76c4cf02f50fb640883eca9d710bca74c4fd0e85539e1d88109093d172e28d844c837f06fc38585caa9cb1c241bc8780a9c7031c0c054e1903a1edaa6fc72d29ab1bc4a6a54dd904e1f0aa6dd36b0a3d53663968768a9af12dc38b54d58cbe1da2a69c5330f6620640ac94d189fe10aaa67c04301755336a0686cd27c5532e22894c989fa1da2a63c5010ed5531604980bea98749ac99d93aba756486aa60c6c126e152fe30285870bb618bc41f885aa97b1cb4a5dc6f10ed152e604a926ea48f1f044129246a96f1bc43b553ff8d824ffaa5ad3fb26d61d7aa59c6f105cd52c61e984528f1317643c4885aa95f01041e454ad8b46194aa55c08d018552a690e924f0929529e294855702925296421926b02c9528e9d38450a9432074419549f88ae4e9c3b6549d892e49344228556a937114434894998f1a21faa4bc1290045525637894938e5a1daaa48c34d291f50443a3548d8c461a5a1f2d24d09720f9424b548b8b520f2aa44c3d308ad1bb633184568dcf1bb42b586e68fc348543f082cea90f104c229548589fe114aa41c129020d52062e281caa8ff185433f547d8c421d72a34c7350ef91e163c287aea85f19843b754278e121deaa0fc59f0795507604880c2a66f4cdc389537d809a4d662d681b6a66f12cc1f5531fa4d6210c17253198cea4b3e39a8778a57351843bc52b188261142947c4fd0e9149fe02583caa4eb19841b6876ea4b314dc2af5251807a010424f405f80be1342925c3c126d1491e2a29468877b12241de52438a5e509a782c5272485150e2a1937c914f150c9ac489b8aa2496244ac4872495224e2a1924691170b24a1748898df25072441c523263d21f61a3931890e7153492842bb8576507a0d2c599034921b629a93368617150c1854865832e4b3a430c199251d21560cc92ce90a706649584851832e4ae2426c19924fd21060ea8f048ab7063493a41698a9205a2172c5430ab508460c982e48323064410843b587520ed21dbc3a9076d0ee61d483b8834706340d141a9831a06a2229c54508a512662438498892b121c24a45598a8615623b5c5470ed505b62a4816c82cb15240b2416b8a9205aa3b6c5470ed91da62a387688ee3151c3b844598a8a116222bc54508ad11462a2845088ab151422a41a7831a069a0d0c18d03411e9e42687a68f7321343dc41bd910606f23c8c8830f211e2644a87889007225440147cb912a1f2a41fc89510c9207643e881c8f4b21f43d247d790fa1f5a25cc88b097120f644588888f07226c3c14819913620623f4c89b0fd1140e45385028fb7229c3ed47f18fe22182405c7f110150536420814c8f2721043c947ab90e61eaa2b2c8930ac920ee449886c8acb21442b247af90aa15923c4c8530ac9140e41e85028f0720fc28144b9907612e20a6c7af029900163c48004837b1e0c002418f831e06f29c7c543271d51ee08f81678a92059aa3cc6b902060c54176536f89c614f49b75477824605ea3b7c5470edd487e2a4921ea7eb14fc9fa53118a9e4c42976c55125d94d960cd9364a60b153c9824881806e220295fc199257d4a460cb9290a5d3066497452678332499a938c19b24e149560cb9254a8eb171492e525b8332496a920c19b24811a0e0cc8682836f06540db41b5832a06d21e3c3ab078d0f361d583cc8d7f123435f5237833248da083c48f020d06c60ca81b0836706540d941af832a06ba0e4c1970391072e0cb81ca84270664109455f8a96157a0e3c197038d07160cb81c48387065c0e144a58912129224fc489093d128e24484a2883f0ebc20f43c987560f22a39c08f24250f2e1d583ca87c30eb41f0421b8332086a10ac1990429085e0cc821688cb153423247818a9e1e023bcc54f0ef1) (q (ReplayFast.packedGroup 6 0x5a96a388cacad4741fc9d284c5097e1cd4a38854f01821504b419588ab7356e43df56a195be0294511569f8c1a169cb3a81b6a0ff0e8483f4c858a7e1b846429368ad2f1364921507f86a21cd43be969520fd418617c9060acff43dc7be823d224941fe9d28351066651bc1cf96852cfe41fc6479697183a067c87b827d21d15a767b690c90462424ab4dd2730c3248de91b851ead3343a417c8237231e1d548c55697a30246cc10f8225044644648fe95d71f6159fe199907f2cfe4e941a887350efa1c1ca3781c52d2a5a5c8c0839f23665a1410f9158ad2f0c24895839f04fa44d2b4ac6190429456688c830921b941fe8ac93a5097e51141a887070dde1cd43be946f18f22b2c294907f0666300a83fcc6b039a5a4463d866d042a07140dd839f20f641fc13e9078ad270764867569189ba1744b47d43f0aad45661a8947118fa0e7ca38946f0e6a1df49d284cf2cfe4564684817f2a4a5a3c1538333185d5a3e84c830920f54566a37947116124e941a8833d0e6a1df45d891591b0a19b410a8d0902921cd43be870328e232b44bf8983269e18d49ce836b2cde42f43df90891aee08c43d9810f02ad45661cf9158ad1b07ec0d7568b8a525a260a495330f7a1ec28acc3332d0a32b461782bf033e419a87fd1592d12465410f90fead13089411590eaad0f006408c5159a2d6456411b90e0ad0b133c25f81af007e01240a256838126528c05d5681a6d204629e8c4d927a159fea3786bb215d59f600f8021275d59ee2e88718acf3169c0d8567780860462b3ac00d001e4ebaa92c5c52a4959ceafa921482c331e40528a5082af055c27b8160ace313742ab566f8a7e18f4370875aacdb11542798556acd714942ab40d381aa034c011566981823db2b33c0472ccb023405e56638d824dbab30c0910179597e23086b0acbb0124252565b8092013424f56598aea15ec33f565783961c1c2e28780ab87047c37984dd06de570cad0d5a10aad59563b0817d0ebd31a663486250c463172634ccd50c4e31a2b29c34f02b95946293855689f31f0c41387c10a9203341e984b909f2114aa7fc7bf014e14cca7f54cb87a6532ab27c4fd08a1593641e9398ac97168c3725649a44a1d8235dc2eb0d7a1aec3bd56478dca16a424f559986de566490d5545a6d65512b22c0070179590e97381caac83033c7f152eb89c64baab1fc66919b158f61cd90a4a947010c023849ea57319a41e9841329461dc20bec7350c6a4ae2095d62502fe05f40959256ac774ebc3bf55d7808a575ab1cc08d01b558de2b582eaac6b176cb19c7f10fa558c604a8682ac5f49aca27562d89821334207559bab3651eab15c23721c958a636690ccac4f15e437450a7a14e57eeafd82f705e641aa853d005214e0bf483442e78df20b9ab12c14f025205eab11c2f506195886abf83b4a907053ca41561f8e2e22643a5547d8032085a449c5410c9e1d82051c4d50a5e029c2ab8893108a13fc40c924d085e51f424c400581460012b0ec5db00e2586e3c9885eac331184240561788261152b0ac2712c2709e4b08c0910435533626c94ccac1f19143b0560d8a765622b05c0cb057203baac4d3a50e6a1c0c3af95890ec1525e0959496ac1334e43678c98ac0f029ca504af98de61bc457c4df98cc637e2a76d4ed0abe581625f84c126f153b6286850b06ee53b4b01c3770ef5580636393e2abff1b1c866471989b21c6424c40df87a6037a9f1d3e3092957f62bc8654abf7401c1788ffcabf31b9c86655f7842657aaafac7cd0f3157ce4108454abe31b243638ce0abd757acaf995f122b608fc7bf55f3843e08d41198f82abe3089c1148f8eabd757ac8768f71045a437aaf5d5eb1ede08e487155ef843e08dc1199172abdb089c11591a0abd7088c1108f74abd346947cb822d22c5579e02495e58b5606daaf1c371172157862e79418abbf0dac1b68bb4abbb13d42ab55db8ede4cf699e85568b7b101c1fc84d08b7716f42dd84d0abb3148c24c55c98b561ba2ad5c59d2b555706113823322c94e1eae095c9270e471aae4c2f505f2443aae0d1292b8247caae2d5c52b91571e3218645017d5716ae282f52b8d575e2d3826b036d57562a8854f0709572685c95c92159574e1d98496a8a7514c97a55d18d9a28ca9d8c72d27621daaaa4d5490e2d573e37886f31a6d573600482169fa3032c7e855cb87665282ae4c2f120e9571e17f9068ab8b429c17c906aab170244ac555c389ee13d491e55c185e2475aadfc4d90d8e14b4a7955bd9e863b740748fcaab770d8408f85430719564608f9590ab731ecc0ae524fa49e5032adbc0a7112556d6a878456ab671b1c38b547d8d8251f2ad8c10f0d9a53ca04fd3250e8d0016053809f076a202c00255af808a02ea9c4c2b9271156b604a8022ab57166c3ae55a986ee51c2ad3c72d26454a6e309929aab4b024410b55a3a43a5686a618842ab3f0ebc28f535f86e24d7aaced26b10864e3aacdd34d2439566691d876eab2f0e6ca3855958572032c078545b8df2516aac9c5b926e956461b5935ea60f4dd43bc47ef8fde4e1498393ab91564eaaac7c045036d56363788716ab1715a410b45e58bca17bc2c255898b461ba2ac3c5a32b0b18342c247af8f5e20241da5509819a542422a5583819a03aaac0c0cd02c955fe40587d2aafb46dc2499042aaf7) (ReplayFast.packedGroup 6 0x30a499c56f20fe4e9438387030e6a1df4a388c831266318cb4f4933833241fc0cd819505c63c2c77e8f731265320e1998c829e1706640ca800d003641fc168827104de193c05e4efd801a006c05d4c83a0fe0b8c0cc819b032a065c4918c8321c243ec14790d09907320c0cb819b03a63c3489b813b1e4e24f2641c1990336065c6414efb8b4a16a43ae4c8d991a07740eb81e11df5323677e81df03a63c2a4a7c73520fe5aa4a38877d274a1c0c3838f8122d20ccca18894f1f3632343ae92250c6a1694aa455c9ab925a848d34efdad263bf2b50d0f7047e3e62b06d0f5047e3e5aae4d5c9221e08d47d555c9846608e47be5549a0fe0ccc1d393a5099612fcaa4813f081d323639a907f191a0e9c9d284cb097e1df4a3885a92c1a04fc20790270909552683f87350efa51c4b518c052d2a57aaa18d5ab269e5a824a7c7070e0657243ae860d244a253a8e4c00b017945a629f94309f370b8c9d2870328de3e6a813c67508f93e6e17591d09f03552483f93a50e0e1c0c25f87352d5256ac6428f811f364894168875d0b56409c13b516787c60ed2813d07f0e6a0b8c3be946f0d761a0c00480190232409c604910320960bf48e35027874a42aa793c2fd204d32362a086490ec1320e8b49139051e4722602cc03190630146464f0d9e4e077c0e98f0c9e4f44e40e88f26a15741a483e81d321553e6e7cd833305b53e6e39a86a70ef93e0683f87351f024ce416a80c09f031cd49d296a90ad25524383877d2d46092c33f846128de1aec171916d28de1aec171913b05223f9a7b9cf731f36459c11f8f809f37089c1148f9a9ee7438487c822d1ee55a96b5290e91f1a08fc8bc56a5ad4a08b41138f7cad4b5a9488756a9a0fe4e9438187350efa51c49d7860d2d3f1d843ae96858a7e1ba2b08d6112d0a3e0c1158f74ad0b08c4b5456119f4e44241149172ab6356c4116823f21cd56c67c482271ef155269d2870728de0ccc0e2505389ba55227d6c95912b64eba631c69d25b1317e00e800f0185317650a8acb014e31d2508ca1118ba45fc1168fac98bb08bc1228f84942347648b782311f4525b68ae90ef044e466a4a7c5a72cea06ca4a6c94d129e444c11d9104929f08cc11b91d8929b43bc8d68241233524a62d381b29243124c49448518c325842171d07f274a1c0c377947110a225b4290853f0a761504508856f003600340ca81990dd21d74499864518ba0b44171894f128e2484b48894c85c70654171938698bb02f41374a118e6a1df4ad886a712da14fcad883330e6a1df433a905320fe150429d850d10a24e9438184cf28e257ecb4f8c032d0a2d8c5648a1118c6317462f80cb05621552b4fc64504e257243ae5685959631d450a8c792d5a31daad8c3332b6159f63d4884eab6325b42a0853b0a7e14849d286ef2cfa56c4b5a907f2d6559f683f896d0a8214ec29f94711afe2c24b5b8cacab6351c49d2870720fe5a844b6853b0a7e148442887030dde56c48f555fb830605eaad8d5b12bf61c64179967cabf71b04366875d18b624fc91255b19ae635d4b488c2aa0a741fc4b685410a7614fc29093a50e0e1c0c37787350efa51c4a3795fb074e0ccc09c969f2d425aacb5995b12d0a07148f582f320a60c2481555b1ab6235fc58496b79ac22954b568d76ad5751c4b3e569fad2a1a0c322801d01221d749a785ab04f157ee83f896d0a7614fc29087350efa4e9437794712d2a0b4412382d50d06002400c8119074a57ecb3e56858a8214ec29f8a3715e2340c67f96ad1a0959f66568cab18125a4465454c5814e03ca4b6d07f274a12fc39a877d28e256243b0896d033250c41d5849f22b20934b4a5159a0fe04e41d3496da0fe4e9439a877d0ec2183425f94712b123214b3e84c50a9e25b4a18801d075e5af428f815303060e9c19986a1274a1bbca3889832d562494b5b88df0a525a424b6c195003641fc9d287350efa1d8430684bf28e25624642967510a21bbc49986450c9e02f413796bd05a225fcb5589232d6e25b4292969090a30874b4287350efa4e9483f87612d3e51bcb5f94c52862065c4ac885105e24562428c21d2d0a51bca62943112b21cd43be93a520fe1d84b4f96a3033257ac00a870710a25a967d5822922f1531610e96850e6a41fc3be93a5098a1d8425f94712b123214b4f860d2cea531499c96ab0ebe5a9438396c10cfe119c918896b0b9e47aa428d10510a20c2486956c1ad0a5afc1a488dead7f24f449f9430ad7b0624a2256b792ea25dca1856ab92f225eca1854c58c1a08742a786550d425a54a6295eaad0b087483f85412d0a5a8cb5b83a7066604e4b578f8f1e9e5aac17b82fb1eea3ea4b5dc5ab03615abeb5796b98156029452556b7ad0a150429d853f0a425a9483f93a50e0e1bbc19987350efa51c435396a123d65accb5ad5b10ba23022b59ccab160e35f46ba8a531abe5ab608780a2ab6317446168ab318561374ad856a1ab5617eab42c7350efa41fc10e96a30a825a84b5693a506660874b4a821d074a5a14b58cf5b044e3d5ab56c3a7066604e4b5656a1ad420d24b57c9d501522bfab56cf992d560bcc7aa56ab94460af460456a98486438ab52d07f28e25a944bf8983161250c429f853b0a8235dc6bf8d61021e028c52a56a7808a06baa18d07f274a12fc39a877d28e256243b08c852861)))) (q (q (ReplayFast.packedGroup 6 0x1a2b97c05b007602029dac4ef028a01fc19d48ef89b24ed2476c4870a561e0a46cc8ed11de008a03bc8db11b2008a03ad61729321a62000c075000201da38ac71509521c72b96c76f2e574e9cb0b491b86c228da48cc9191236008a9f1c4df0a560ecc36693e2ae531bc41b4931cae4f1c2438182eca937188c2e7841307a6526ab92c53107665802b83c65f0d2d574e29595d2834707740d156578486595a7d6c7091f59568629495a0ad231bccb484c5dad5e317224ec53309394e5e26d93969e0b1b3c78253e586ca4f92b65c6132e0d31361b196ca9897313462552758df249d2af6c21f2bd9578eaf187672bbd54ce294953290fb052443e49558a9e2552745c5a91d155c8e396933498c716e463155fb824657ea8b4c06522d124b6048892cad1b00fcb465721812a084aa7cc12d29f106960c681a490cb0934432571f849a2152417c547105d527626a852329395b3627096ccad7b13acb5e54ed830e53b29fac4e327e94986930845f08c6170c23c867eae3b13644dd5597ab2e4c52b8dc65f2c9e1db24d6c10f13595c66396836926915c5e3e28168a647062492c52a78e0e1c0c9ba934f0ef9453e24492a6937751442809322935b148c26a954c934f104ca58495589160eb427886fd09a124ee49c893b135a189c4e44943934e250c3638954934f1b3436489ba9273269c31186291271269e4d38625126d436699292f49e0f138429b9368991b323478381d903be4362899c5390abd447e1d5857f0ada139c3729368a1af19f42324f3b83f606ca789c51d0ec1323679d914f03a2447a420cc8d2266210486b81db1e253c361788f0cae2b1dacb89c4b702cd06760ce9611048256c2b88c7bb02bd5c263849708a267323479090f103a244cab87c1fd2ddd5c36272849eae1713c424583ad0e025c2609384d0ae0b0d04b825707849a1952b82c10f0a5e4bca802d00505f23ff2b81c9910766264a429c09110a55c0637893028c1f44dc328860f0ef15bfe32e85cd0d615b3629b849eaa2b02940538b6c9d17126c1e64e838bc654523a5c2c51d051d163a284f50e953a0e31286969d0313ac9824e7181a2032c50d4e6f82925b32735c559269a05a2714ce29043239bc7388e83046639aa738c2211ce139be7458e6f044e3a02b7ecc031cf23ad41198e9a9d4f39cc75382331d1d5bc6109821500125bc2b7dc0cb019e2f8ab7cc571042d5bde1c892f90edd5bd60cc82170af6008a738c21f1ce15bce00680c29253011449456f18ad206ca72dce5b1cb1397604882129cb7397410f8e5aaddf1684b76c04503653986a04921c9c630e1c7304e2d8b7e0712714d6ed1c5a38c41198e28addb5bb473782391ce15bb611a823f1d155bae2df831903895ba61218eceadcf00fc0d956c183ee5b02b72c7930fa15b8e2058080ada75b4c0d456e18b7e0722b6fcbbd07662eda108c6b301ee0842b60c5bf00ba072273dc5c5038939a603081c29c375b042a78551174638661b88d4c9c2f385c73d8e1b03a239ba70bce19039e075470b4e199c32076c73456dd8c0a18bab6dc05d038d5b6602e81c29d27017473ec5bf038d39d67498e751cd2077473e4e7583ae073c73a4e939cde3a4c0e98e7a98b31444282960e989b15342a78c4c989715342a78c590cd2312a626c66318995b5e91d87709cc35b4473056d586d20d8c5c84c4d8cc23132b69d5f501595b462a5855103155b3e3cd80acad9b1cb49a456cb86de2e8ab64c60901120642b63c1ef2d8b0174b61c5c5038d5b062a785512d7f0d9cb5bc36517695ad602a818ead671114b0c56358a9a153c34041a38b1a1a342d9963503455ab634696ab8b66176ab54c54d0a9e1a7434056a38c761612b50c54d0a9e1864b504159829214a40ac4c2996a2033461456a18b8a1a12b4fc5c52521068601881a0ad2700cc1da927d015d5a160159214accb184c12692beacaf164caa49613a4ee18baac4c5b30b1a58d4aa453778c1a171434f9376aa9300c490a4efd88024a1a2b1c5c507560664937936b0012025c04c8efd0a3d15862b085630c5d536e4058794a863198c22a51cf89ba136c6ea5169899e1de43bd85c50646072a8acc03b2cc944de3068650a1c3139429f86dd26d141fe2a094da9f37166c2d187289f03136cb284f7389b60b92793c0612cad3c2e45688af104e4d9c22884a70aad253e7c790ed0486468249ad613042924ce020859f080a0f2a497c6130b4e094c32a492d84a2011406148e591ee173c472492184a659e2171d3a50e0651c483f82e30eba24cc4a7856d0e6a5a143b042e3866624cc4a783ab274a12fc26594710e6a1df43838c631e4e24d42a0856d0af6195483f80170a763c2c242840f004251bc38182ed04be07243a982e30dde04fc09d8921214e2542490c53b0a7e1484855892f124224b2785c3a7027e3c2a793c7350d3e1df2490c3ab2d22475c8e78921209524d649a854f1266253c1d793a5098a1cd428f83ab0af6008400e856d002e0b8c83f87070e0612fc3be947128de5624176849f22b21a8432a82d1049a07240a98183215241f414790849e17103c24249359266253c2bd801d0c9e085c3278933129e003c2b681b70c9e24cc4a7800f003a02ec83f8933129e4e9401082e30e0651bc49a82ed1ee524d64998935129d3bf629f8541079d320e006801b0a82) (q (ReplayFast.packedGroup 6 0x1f140b3584789961de2a9bc6230a6a029c0ae88a38f6e1eec40e88a32a6d61161b280d130870adcb8b54e188265384215584189ba59429e4c52d279160fe1638392b07710cc28f582fa8821c52362d82f0d8a32bac17c6c5305e32a426e9651109e1ff41b2983b307b0ad4511583b871e60e61a38adeb05f1b1492c982f306f1b1c6535835859a0334b8b5833a6865942c18c2b7056a28bac17c70f24b257e2c16c1ff25251b16a0386c51b020d94a008b0a87db0fb4423582b86824bfac14cb550719609e2939052b0470d0458546c5a80e1b14c118d62a9331a64a4c8456b04b147c30a841eb04714e49e1540786ca5d62448d407112160863fe8836aeb30d0c364838d0fee20f4a6b975909ee4bf2a6bc4ab29ad5fbebf792fcaecb604c1669764b03f11742685817b0261fda362c6c5195e1b1456f83472f930e1cbe45565896e5592be4c35521751b1636297c916151b1636297c9302e3602965c49f25964dc2362d2590d8960761b28168885314c43a484fd0851606e43d889eafd30ec4bf45819a14a3be40ed9076aabb0334209955d02b95f261b283430d925f241c697ef8fee12acbf7581786ca50029d4c36527516056a198392b027173c26f883d07d612cc9cc57e582924f92a9fc78d0ff51b16a9f86c50e1e1b9c1c38355194e1b241a190b8aa7f1b146bc46cb86aa42e2362c70f0dce0e1c1aa86c50d8e42e41a3834315bd1b166579313161504361648392814314cc0a483410de20da4a9f97e527aa4cbc36286cb023604743f987f50fee1ccc99d87b3107a1dbc0ad815d0e3616cc08680a10f094c4e26c86cd262558a6b148aecb0230d1c97f53138292043c1a09312b01f0b1c1c8580d86ba0e42addc4dd2b75602e379942a988b173c62257bf86de33ea24ad7bf092960261d98494906714ac1d985cf1065125626c852b09295fe67cc8f2301c63f92af8d7f92be233b2a35c70b28d5601e1638c50b00b0944a0e43c78b4a0f1a419c4df1065600e0688cd8b0031cd4bffc37b0ef5587e379961eaa7f0da43789747071a12aca9f87f6a55f4abc20757fd86fe5fee8e6905705ee4462bfcd5f10d9a380abf5c0d12ae9558e06695632ad54cde94397eb079520ce24a8833249a204c4439336afef174438a5263a4c61c5abfac61d083d5fce1668392afe30ad4077574f823e5d3abf7c83d29ad55ae209956a943f188c3138a1eafdb159c33f57658fee0e4a961c4e12585381e703976519e54abe1d692aeafd7169413854eb90324c94a7557e982125b32bf3c4e129465e6abe0d36b2f815f963789746aa03173c659471d8f2e1e3a1f5c83d10221c74a8083eaafc702a4313842eafc349b407757dfa69e1de2beec7090ef15f6e10f910eafb31cb46a657d78b3617e2beac36906c234dabe9c2af056e3142be8c6c70e8d5f3e3838780af9b0dc4a4a57cb8dc24dc2be4c5312eb15f1e2e78698af8b1cd4b0757c381a205b4a6e9750af831d843af86d924495efe4138832af7b0114bbb55538ace554a703d7650d9a381abddd2e703915e262b39788af7315d42bf870d2e6d5ede2b685750bf15ed62dd85f8a1af15d41d6857b075e435aa79c4d929e55ece02d80d6af6339e472a82f71d49544e0269512af5f1a7c3bc57ad9df60f1abd5c5690ae217eabd4c04903695e9e2e8942a8fdf1fbc1b7830caf4b102c30057a3811a035abd0c0ff05dd5e7e3858705244950662e79418af3b070c0e2806525cd5e6e27092c329165b32bccc40124a20f2abcbd33b24e95e561cc90c0af27026410d55fd8ad657f2bc8d2730a3d5e3e1199124886306540cc826e885b10b42798430af1b360c1b78d04a8330ae4a0c4c458ba23112a0fc3ff283d4f2626c93c8af17169c0da57898ae21942bbfc5690af21b92b25d77f2c95509e1ba9426af0f15a42bc86e2af0b097c32b45a9849650721e7c5a9008e0f3abc1c7090efd5e062d185a509495dfe2b585790ca15df620986691e161dbabbdc669019e585aaf9c413019e57cabbcc5a7036d5dde2d581b4aeeb168c37153ab8f824eaabb9d17922ca08cc874577187ba1192bb7c39b21755db639a8760a29f15341ea914eae970f4cba55027a04e1ac2bb5c0cb055603babb4c35d05c5541ea83840e91db0334aba4423a64a493429884d90d8e125421188eca9530ecca54576788ca0f5424257658d8e1b24671442388461d0abb1c05d0395589e2b49626877b138c1de576187d203cabafc50102d15d769288144aeb70d8468656d5adaa2ed2bacc343071a4bf43fa8501264a5d5e1a186c90e8d5d5615b86f10cc20d9cb7b57538cc65d44a4c948caea3198cb0b574f81960d949e2816aae830da4ba084ab24c95d3615d82c118055d2e20980cd02ca5d26a6e8452a85750ac38d42c385920b0c60154138722504c186574786d24bf4280932eaa6f54dc3a4574590ea21dc99d88190ed654de27a9536ae870bbc19257418de20da41c893c70fe61404452573f8d925cf63118744ae7749ac99d81690a0252da44cc8990e8536d687995ed22c132e66da86c90d8e32e26daccc10d9a36d2b9cc2170ad206dab9bc3ad09161342b9ac6270d2d51b6273811528d93e5e7cb84931e99460eb9a823d0446460ab9ad1b50462457ab99c5690ae217fa034c12500d15cc679c91fb03be44628ced19d234a124c81c43d987b2) (ReplayFast.packedGroup 6 0x1b24c1354a789ba529a735c1491cd559f6b3e80eea6174c2c96153798306048c37e9378b2cf46cc8a681d703aa073c8fd8f392232659601f99638b4206d2cb0cc970376304acafc48f09120462baec4e7022e5d72caec6b905d54f5e29f966f27ae1d6acadc053004e038c0385959812a086acabd40d021e20dc3dd81569eeb002406d494f929e3dd2caac4ab096a0fc2ca9c08d0046520cbd95951aee23a8ac7ec72d06d205241a39849071e12dcc7e594f89ba0b92ca6c82126765322b23c4e70a7a591c9b942a383760a8aca5c6752a39652600881c6b28f1bacb8686e4ae73093cc9182ef00325ce2ca2c1dd2a91253eca2894f046608d47d3494fb28a3e5411f894eb28b090412182371f1d3dd6ca28f751ee209144a74f7584763dd2ca2d0f31ef208e48845943a5ce55b2ca0c73526c564fe30d8214b19b208493598ccb27b14942ac593b8826033c22a9939a85a48a2c9bc53f0e6a1d6ac9ac489091a1baac99c367285d64c61be9924a6ab0d7c9aa592faa3e56423c0c7090f01532622b845509665322c96c6fd24be142c3538778b2571c2410d861b0ef164a627d816cb24f1dbc9d38458adef19a41b382b52ded61a60b58169096a12dc27f850108b24e9c3b8555b8826033429980a702920594c3487bf0f8620643d2955ab24b048c0c2817eb23b0c64c8e59238016002412782170af20bbac90c0270b0e109cc8fc3e9076964760f381c2915f22bc93a591b821e0d247a75919a77a5c8ac8bc361023e0524c245915859a50242ac531d89524c72c89c3690719644630992beb1ab14a42ab539b81824e6abc9c37b28e15d6e6a6865f1a8d59b6410926b31a9129e3e1966d104e129c22b57198a4e1562a84c0cd24d62084a42835d2a121dfa925c6df09ca492ab6ad75b2da9576626a95d8aba7135cae9461d8c3a5e4a9fcd3fb27f154e626f9538ad071224b4155798a7e55e2b50c5272e31158eb508562aa6b137ca9a489589ae2252c87c5e10e51643621e86b0882f105c30f590b8dba4dbac84c84326bf0dc49af59078d9e35dabafc5c525c948f608f923ca6bf49acbaf935eb20b0d841b48d30aa530254a94575f81965d7ac34c0cd30d21152c80c0cd320215641ae88430f0249ac41095098cba5422c81d4c326d964062ac9485108563fea4287f2aa1f0344a87409f813e1fd2c7ec8a50fe563ee935933b0eda1dbc2809712abbb16ac37544b186d21fcc3fd854326764d9caee84b0a65b1cb41a1932cb1f309d4bc5826ea6bf4cec935837109624d7a7bac23d1ee963deac8934da69a1562c7ac5a30dd55d36af2974d036d63ce1d783ab089963c63968748aee3123c24682ecae371dbc259971a882b1054bb8523d8df248f2c77c6250e9122bea9888aea90b208493580cd02d605a425a9484afe3032cbf853e986ca4fa2c76c3610721567e245959eb1d708b48b258e9865a30cac73c41731cb170c33f58e38e6a1de433a86710a9e1224273946109a200541f058e1889a105424158df891a1ba2c6ec64f0ec5201e366944c8f571eac40353db8a9a4f6ac6dc0cd2a1b2084935850109fa54321e1c3c3093d63660688a7caa170334a8558d79006216ac6ac0cd2a114d76162973487e74d741f95509aa1212d422b469b8c4a0b1434d58d38d8e1c4aa87c7790ef619741ae966d02d213dc27f85572a1e1152c68c70906ea1dfac67c413319b0334a86566d8f8649ac41388432cd95536294954c87db0fb49c7554b8a52552c0ac58cb8d9a20cac64c3db09a1493e927921cb18f16ec2fd577d8a4a5df2c62c55726025fdac61c6c120a5630639a966f28c262fe9a0934ea8731744a1c58bd8cbe2c4ac5dc735267162e60aa842cb16f1cd4b3792a6b16b1b04ac658b3a6e212942719286a54f4a9c3bd58b18456421ac57d077039e4202c56d32f310e0e32c55c049023148c698897d724621d6ac54c87b2f8d3a2e0258e8ab14f090c84f58a5914e0e3a1e6c5ad0799628e4218f72a917127ca459370afd70f4cbf558a187a63dcc421882125615596ab2838cb13f551c3fd5565a5fa55943fb589d86d22c32c4dc049035d62663e781a8b12f33bcc158d36b12b1fd41c958939df241dc0e89080b0bb1374c2e5891823e0d840b5404f89de045c027588fa8464dc2c2ec7f30ff64cec9b3985cb11b066c0cb8324b11719141a9588986824f54378932f310f1fd43d99410b10b4bfcc41c341195162069a6830aaeb70da4bad574185921744ba0587f85921744c17587d86321deac3dc36526a94ff639a93fcb0f3142c3bd58778d9261d641e944cb0e70dc40b4573fafee221c992973eb0e31bccc1353ed823e0dac9f6586f869a5cfac36c5a50b464da2c35c6c928991fb608f836b0fda4e72c34c82b0f8e0592c33c6c1094553de20994f6b0cb15c4329531ba92a4c6c9e4586380b6008aad9c4d92b6561863638832a9d314c4a74572589be5c92a91c4df2a45617e1c7943302b92a0e5418a6f076629dac2ed5dd296d616e15a82b715156166279815ca78f0d8408f93c6b0af14cc055815cafc35f840b457efafde0e32c2ad2ff1a09614e0dd9080ae9b0f0425242c38b1a06a215dc2bb2e9a0b0c504585182920d1c9f2584f81ba3f4aa4cc663293161363128744aa53018406b449587661254a94584ba94602f2027c3bf24a2528cb2d804eb093))) (q (ReplayFast.packedGroup 6 0x41aa593cb270152293ad16da2d014a02a45965a2fb45e423c11690b4b45f09141189086b45b29d405589e2b45768ac7ad821f1ead68ae11a822320c968a63d58f6d214a088c8495a278af219623d5c21d0181044e3d58112b0f761ec11e8231210561ee8478223213d196e7ae8f67044a3d6a0c8c1910b26196c3b25859819a052405282c101de1e7c3d098cd0f66616297dd55925f661eac52c149068e14a4c525a25830a4962a9fd53f071563ee1b498faa9931f1c45887c3104e033432f94c8a72b680491d9394b4470d041c75a218b320edcabfd57f0349687e03080daacbb0134b2e595586a2583aacad4f90a3a53923d1d59501961e7c3d1926b102265540b5416d823e1be41b7816ca93f19a4a4f54c7a98e4872a0ac6fd2829649e33483d30826649ad0ec6f12995617615a985d07214ec626c86c70de24ec2d0dce890e823a5aca9c05b0076654ad0cc14930920e3c25b87f30fea4cec3d994110ed5532e9c786691086208499d94caa7d70d7c15a93eab42f0aa41c95455a8aa1d22d0ac0a733061e7cac15a13802202f2d08c18728891dc63348770b41f14cc053909ab41b14740bc5a0b8a7e147ab50c1492d4154eea9d993cb4131b74cf15a07a4d655c2d02c4a90aad680e0a48369068e05743d8926b267655c425b9492ab97137c36395cab403032cc395409a8120c2acffc2af071167f62dd85fcb3f759f42ac59f9818e03940c097f186ba0e3a936d55924da5fc2aaec149014e5572cfbd9830f61594e0529652aab30d94aac59f586ce5df2a9fd53f08a91e9e3d387fab3e712acb2859f1868226b2cf7c43f2ccd647e2308680b18f1684c6357a98b565ea2c3cc6fd30f2497a266c58b323d0ff626484bd099a130c2dd820907fa17f2c9cc4133272114acf6c6f10edd67ae2ea86f12d1d5f3e0e28e7b2f9d67a68f8917933cf0a4c8a259dd8de26772cf2c52d0d8e4ecacf1d25902724b0abb8d771242e1af428f59e185620a8acefd5eb04de31c2ceec6cd29e548de9398613246d676e5b393c782924f1acecc3611a11673e6569907b20e362a4a8d9cf12a1675e5bf83b31709675624682eeb3a7048c0bc5499819e52620b6c4f902d9674615a8a8885770aec63899d1187e0b1450159d1857a0afc5314de58d9e3792ce3d9cf17152546ce38b8c9287250c4a859cfb39e2ff43678beab39f1b243668becb39b3d740718ef0b3970d941af8b90b39349f4059569387d25a4ace3c6c717095c262a7970880bf049402f54ada95a419ab69c2430b265b4ac32c23121bd57462b39864a95b420c1148f5c95035e1ca5649cb9502574452749b9997237146d986cf197d25464dc89510d9e272a703c6c70d922e12702ce071c1e33c43678e04b1cb134430a98e4b38b049c091837aaba31b1cae848ef8de223bace1c36902921cb41a3932f2bdb12dc97e52d1b0ba0e3a884d93f2d2a1de22fdc5fd0bf61c0496850e3a1c657bcaf6915aa1c743b4884822521c5668635299a0b3835e748a259bf83fa4c5aa12c52f284966f627886fd024615440c293c30a0e142c28684d12a36118c0bc59bb868214a497959b98d466682cdbc17501b95ad60a0813309a14aee01596b525764852cdac25b2d1943e687c979cb367164c1219548b34714eccd152b18cbe1cb4a4688750967208499d92b109661da2c77c535069e63bacd8c03d023166be1ae94b69d733ae4bce914ca6571cb49955797af2e210acd6c6f1326552ce26e94b2b13f627c1c755478952551a256c6c110d911663df87c30f06209c2568458b35705241a39848b2531524412882b09721f1cc9459a9856e578278ac18509d604b42a5870906f253e4c9292ed0a32134422f8f14b34f1be41b198acb34b019c0e359a38e6a1bf4bd793510eb56686986873b2a35531eca6884289631fcc25888a7267612a4a63599f8cc263eacced1ef221e08ac8bc599ba75e4b3acccc36931f64dea3e2c7c528f55e069b3830a87db136c1e983ecac234944a4552a1816e02e401147af87521eba94fc6fd0efd138ebc084a526e2112427194f0a38b16fc9485101843a084a260c4c1063e411283ac2f705f641d287cc31f253d4126120855aa08b4a840e4806509a14066181855aa02f0044004808085ff405c8e2904505fe0bc48245017a02e406488682fb21f1406617983012201405e80b901905ea4082822d1c5208a0be482751c586060bf417b91c4ab635844ad88245045e3dbaccbc68b2db9416601a803920b1665607b8110b3271c9c2038600834f165c1818035034d5b9601696e500e166462c681a6b31f04b43c0998d8a3a0602983c675275e4c1acc5c37705c5662602d9638b30f053c0bc598583124f0acc1c82124d60524c6754e18a664b0c7838109076253840ab53f186d24d7c15a93f08fdf1be43f7476584564ada369c0f709261acc08887650da5660618882e8b2ff07440ed9134b2fb403c17b90aeb2f7541c2425979b2f265ec81182f3220565ee17e82f1209565e6887905105ee471acbbcf2f07d2478acbac3d7081d65ce27684e9090965c620d8464b2df004c00c80daacb354942e280dd2cb21a0433f92c10ad24dd2cb6c68d0d1e4832b88d711106d65ae174936502060512cb4c0fd02a552960a494a50ab1248e4208922adcb5b940d2568f89ba5a3ac38c6c930e15cfe364973eb04f) (q (ReplayFast.packedGroup 6 0x51bca254b6f98f651bc63882b70e6a4b04bee8b6f16cd317639a923096df13ac16e93c11d323f94b84845d1ce12b361e9865f2c9e52ea50dc6c10eb528662e790c4942f31fccd586f133b611e4b5e941b18e211dc1b3847101ba2b344f48a171432286c7389926959b0d9c3788b6f152e2b345678ad10196649a5b7c0c116de052462e926c96df54545b780cf1e8d67d691d9a00b3b72b2cb5e8c7133b6061400099a918f5676e50a96bd18e22d9c378814934021f1c458993318f566ae1988c7ca7170d049c559a986ce66a2b8dc009036d519e1a08392861b0c34c9e5245814e64f49228156a5fb0d7c9ea4c758df267d2639c0a724d92b6699d88210cbe5c6a50fc14906824bf2000cc7308e60004b5e84790cae287c567946715b1287e23996bd08f2195c50f847301824e8463a4c8996e62d9416699da86af140424e400189d65114639847301820d5c92c84791eda195c86484272186544c1ff840120ee431c77c81df0b1a55243e887930002029c56a862315b10d5e6388acf06ae3222c9cc361023e66aaaadc0cd059a556c25a9938b4970da4d205a49902e10bad23c12306fa05ead20c65f29920334c34561f89b21b1cb0f5a3d8df21dba3b6d3bd0ed9519ea338ad4943f287450c8a1f219168e632f862324194ae637c836d257167de26b816d819a05b227dc4f9097213ecac05809829267dc9ee483986f25e0a416c839105a6022d1ac53933095fb630697ed2a05650eb2d95e4ab732dcc23c8b6aa43f14cc05381492b72487ac97d297328552d60a480cb29695f0e0a4953325e2059a186d245093905660a480a70df2486c08f836f0f7e1f043d9938502b21274179830cae9b07dc749565d8d72485ab2ad2770349567e292992eab275f0c25a9574899b00b426654b58572029cbf0541f82ca210c2558556a6b31bf494f95930ef54b7e1d9880ea557153c73d979d0a2e546a929c3191cf50f2602583c8a11b53143d38388a10f04ec929840ea10b438436e853f1df652d2841c1c51cf6171c3bf5079838a39ec38392cea0df071473481c30aea001c0955065803a00840a9959e9f970524a284fc987360b8a7b2c18716cd3d6e299955c9eb3137c27c4f43856a1f12777c3891ddb4d0c90e4edd8a7e1cd4b2a4cc7856a033c608c3d3327120a606799388fab0ad43c3c6693275111e2cd869d0ca5072630686a10ca9063e21f941e8053063c0148231044a08bcd1c8621043a0724c5890b3212e07e493c41c9a0ee07247b1882924f10726ac792930b5a41ba0c7c02904620894d1c821d031e072483b84471eba691c84e444783f266fc9498f648393063c0148231044a68e410e81c907d2111c3c39293035e00fc76c478783f207fc7784447a0ce3bac1cf9a3c8423139c9b441c9831e00a4118822534720724108906725263d72108c1c9031e00a43ea8231043a4a4c1088f61072e0b621e6c3191cd108461478297052a3d647b4969f1e8507260148231347208740e48025005a0f3422382111eae55041488fc684230f34223823103f60a4410843cd846208948338ef103d20f34148907a839300a41129a39039216d43c381f9347207242da81ed20c507260148225347207243c381f90fab68e483b4787a0ce079c83d4447888e3bb40f28eea888f07bc0fd9062879b08748338f5d1f9600fcaa041c9839a00a4118822534720a440e48211214a07ec83b4211843a3bac76c8edd008a55020e4c0550392217c3c98072839301542c885db0c4e68dc266418f805208bc85d4029b472188410e9065005268bc84380450476420c0fc81ae8053331c8458591079a68e48328621043a68d40c781ff03f20804777987b21064234014865b088e69020c7d0910b220f8c0d792930362001c0058049007e3d6c2b3856b0b4240047778427211a124c7e488010faa1e1c0c790911822076483c81c9060e0c4c1089084982330349b78c10888f216c8008045088d3f2601b92aa998f68e483287e5809a08749ac43cdb47241941e681f90fc9111e40184468fcb0f34d1c9065043a1f94cdf908c8fcb68e4832821d31363f247779a3920ca087493c908b07d24004b538f5b084e648440087d5035e002cb5d81b1212215ac24987e5031f0bec84282ed060e0c4c83c80550b6a07640c747e5998e331429e965c879b68e48328621043a61ec32d8045035e0874d1c90650c4261ec32d804521065794848858f1f923bbc1e687e50b4216b4846908b3492111e01683e9076e133424884210232006496f43cd843a68e4832862130f6196c0228fc91dde4004014908b250e0f34223974c80530874d1c90650c4261ec32d804521065794848858f00526926404885f3481691e2d0958eb48307340f3820120f242342da83e90d1e176a014c029043a68e4832862130f6196c02295e52122163c95583e9040242327e4da3920ca188410e803f348261ec841865b348a07a483c82852a823f22d22c21d348700fc0d75a41b4724194d1fc21d2d19044e44080370926044ad1ec20505b168ee00880baa72707c49c95a398456424ad1ac21d2d7616acac79a3503f261ead1bc80b0f2a01cad1ac1f90cb568bed178f5f1eb608bc7b358b1a0ca41cc117906aa5ab4b5412098b0a5ab423c11390b48d571aac96a4f3b807e3cead19c0412aed68c6d189065047e421ad18c22d0452) (ReplayFast.packedGroup 6 0x5cdc0c2831d02f524de4bd870f126e25acbdb8a18904b20944558acc926f11cc45f9473118a3da21b9c55109d6061438783730a1a6612388c9070aa203ac387857f0aea1c4409189a3126e25ac277973713760ca438649bb81d61c3c0c18551134624dc4b584ef06e6237c294850d3316261c88f89730d8e414a4d1c1830246154407586ef0de25cdcb02898a926f060c0918971003a005c06d88df02fe14a41bb94cb13151c46483897101d625a449b898b11be0c2c423883d108a493426e8711289a256cd2b8973281a24fa388c97101d625a449b898b11be0c2c423883d024613742a887110e361bbc379973712b6139c4b986c728be261a388c6c107561c4449f86c92606261c4b9853f042124de46f86f10616210c99d876f8cd20d9c3b749258926417a465c36733c903ae07588cb120d243e1a393289197260c465833712d1232e49b854b13065c2c465895a82d305240b448cd868a6162465c0170aea072c00e80eb01c20d841c3898312e203441bd8fdd03760ce449247ad86de1be4b6b921a81d703ac3d6897691871ff49b047ad830a230c4c187ad121d231646f80a712dd1eb645f931509d25df44b8898712b6237c1b197230a6a0d1c45488b10f66206499287fd0f5a0e3c4b782cd08ee25ea461c98312e215ec2ba856d126e13a44d18969030e53b4d08925f0cf614e432889bb118623344659a39118926ee4b4800f003a061c92f8539017a25bc9d088de9347003c00e847708f202f44d1898d11c606144608991014e0eac92c97031ec5268e46f81872662003c00e8477017a11e41d5896f117e25acab48972926f03ac4bb490fb3b6262a259d94d26d9129e253898a81d726ec4c18971117e2b6407589870966241c4c586fd2a12210cd3744b3894e1cb448786690a4a104c78584b30ed2210cd0248d5a6ce5c62075cc75117e154c4b883ab075a11f427685f1081e01ac067873f11aa243cd26852509aa23442ab80a7109e1ea407548d58756438439f89a3243a2354421884f11d259b43d4865d01d603c405282a5139224da4d1d965342a268a46ada15243a210c427966d0f521974ac180f101520a944e488d498eb154c2404ad9930626ec56c88bf12e225bc4c38c752b5254744b4865d11be524615a993a8147028c053833d02ad31d64c5896f0aa225c4b85895b066e31d44b44ad995b225c445f852712de25a4d3788450f66206499288df0f5b0eac1a380a7341e12740ab850102121d1c36084930f5a25ca56cc8bf001e00744b788df017a029c0c18f6c894f03443348371094e61a24ddc98312e222fcd38897b34e625acd378843104249ac27683ab137643842a089732922262c32f950b15b2531c483835d018e048cbbe817f12b6060c1b18968a923154ccd587670a9e1bf4ced8735320262c24ddc8df0aa666acd378845264a1ecc2768987292225cc4c384d5137624faa48c3ab0a7a4da4d3586c102125242d39c55307c6120ad38c47512d669c446f5a6f87565c64d375a71917e0cdc4b48529271e213c3fe884324d60cc419c893f12b624941a09227058e241c1c499db06c6262aa48d491127d69be90e898721c225cad36c0d130e569ae29e970cb4d303447e95a67868e63c2a0fc52902920334253966d283d698e2a79a62b4cb1b1c0c490cc936b1b1c4da58b1b162247ad31d98b31610dce1b997b986ee57ea1b9c3732f71272632286b0936f26dc36389c8b4c30b341c857b982465ee2d2fd179234e08948f75a5d8a7a447ad2dc41334b30f4ca905a5789160eb42739708b4ab1b1c4c95a53ad9a579c783598f86f2663acc6c747264a511aad8c379258204b4cc654a989aa52a2ab8c4db273d06760ce95b0aa3f547cab85a4d8756003c010801d002e244c8708918b357693447985350a5e66aad26c5273499694628e875aafff1bf4bff5a4f870e5e4ad26c5290a466592cedc12312a966ae1d589c321c226d2cb2c3ab001e008400e801711b2438447e5927b26648ecaac58ed89ce127ac69c537223d62c639a9064af67080ccb252d5a5aa62c2bbec7010aa204b4b9b574f89ae1b3c9214e6f86e239baa7fc14929fe55c2b3ec5170a221342b27c6050b2618b493b9684ac6f59f42ab4f138a1a3c4aadcc6631b59538e0a394e2aa2b2a44a5dcbff1bde3d6c6fe544b84b65aea9f1c53f26d148c62748728a18b05d4bd95085848e3cea7bac1ff2eed3d9626b85cf31a53b660728ed89ce35ddc3944c89811a5914b1c4c818232001c7ba4c7b80b6405c06d4b7396e60eac8704b75aca212a4a4945f38be61ac25b9c4e521092db6b1b81b496d73c040ea90d296cb15049ed4ad1870631e250bd38f07a656d250ac2b70ed91a162bc868493d30db4bbe43838706506c63f438398fe5af44f48a1718fe31c450a8c6b07060b34ba743838a7631c41b082b518f611c456880cd290a1fcc1c7833d01ba3f947f886ad2eda0e0a568cc71278e2b4254bc6dd0ebd27a66408a1718fe2dac7b283e313d22d9429d8a97101a13ac6448b7308ee2db4060951506722dd437981391eaa2d8c9f18b7125865e6c36c994300160bb47be82f71f41322663889e90d0e322454b4b6b98fe56e43438b6b13d25af46388a97059a11cca8a80c105ba3e62640cc7f16df13aca224b558de60b349cc8b5531d9285e63f8a1719022dbc29d87350e12))))) (q (q (q (ReplayFast.packedGroup 6 0x5d5c2968535027205049658b36a1a7434c89f5353a4821cd41c3835526a5256e4ad92410e6a0e1c1aa873b0a166a3c09c9a9135266a343739a94966f2a9c59d8185261e2cdad4ac34323e56a4e198895ab5230cc4364873b02721cd42859a8d320d6a3e1b2895b06621474a7c9241153a14d428e94f90e56142c5d8975711424d9c18593c317596a3627392cab517048c0c2817ab5130184b21409f813e5fca4adc35f12b53c16a92914492b70d941ae924115e22e4429a873b06861cf428e872b0a16048c0bd81851a0a3c149ef8d031a12139c37e967d12b66a1e09c937092b725644ad86c10dbe1d1c2c288a107ae4d9c9c78cfca7ff14d4395850b0f664c940ad93ff0e8d651e94685ab328d68e639185bb05fe0654d1c5a858092658ad40cf5b1a5969e628593c2a4830e1c9209a8106f60d7439a83550e6a69e2d40d241070e1cd41aa982335024772d3cd82334f16a061b28bb29fd3476c140828d1fd169fe3ba91dcb4fb0a4414c9140af930cc41755241b4fe0de428e812d03026a04be49a7d0e6a608c1968709070e1cd428b854f02820cc487c8325248265bca2e9a85109e1ff41c982b514ad6a16294830b0aae136c6ec5a81af920614d405a83865a43e2d40c7351b0169febe4873534fe06146c05a7fb4fa1cd4c1197c934fe0d74d408175070e0d5439a8a57280214a41c387350a2e153c15a991507121fec9b3938f1b16361c6ab84f1067211bc61890f91ade06ec0678fdab5031cd46855a7f8e6a608c1c383551a160d7c8ee57c98e6a608cbe45a7d8e6a2c2ad3dc29f05263fa67f4995922dd69e639e91dd06321dd48a291f133d20a7c10d80951fdd434e0ef90d2b3ab123ccea571386d25c4ca495547871a4cbcaa387fab4ef05d40c55a75891a123c18882ecb4e703a405a5a7184ae2152d37c68b0c0a109c3175a6d8e823b12d35c48907fe4a12d33c1e724a569361848af0b47316842c25a2b849e5a52d10c5c5038e687e0088682ab0f161c317448b891a122cac35a1183d25b6a71dc27f1c756816404886910be15842ed59dd8402658aca2c489098612ec207843f2a2562ae244848f315563662c681d30b6a176ac69c6a32c3162c62cd86a90bf9618e2dc986299171234244859d0e461ba2633c6cf0d92322a630cc670d8e3182c31c48d0916166cac258598d42183433f581d80a6039c0384e9383de3a4abfac04332bd5ede3aa97b6afcf00ec245848f011a618a8adc2211f4d3de67bc915b1efe08bc7c7515b848a08c48ad4f799f2a458411691a09edf3dbc11a823d0446439a7b7cf6f1ef2087c7c44f6f844a08dc7b757bfa50e5ea49b4539582921cb49ca57b78b4664d2bbec5670ad219f2ba9c017003a035ab9bc175073a48fc0ba839d06f605d41ce99b7031613ac22f93c1024e59f4b69570fb2124872b81c1492e2d5baebf28b8eadaf025406b56d386f65f741c056598f1618c295ad45d0bf148fe91f837aa26f14e429d91368e0b1c1495a4f97856a0adc5424f939f2e3e4aa56da2b2959588606598d8ac1f55eca8e533d8a4e137499e94bc863b0b1418e43b787d20edab00c08d08c2687aaffc6a72c3112c61b484b08983133c26055bf80625b4aa52c529294956a60cb9658a8e70ae4a394f0b80723c2aac1c24f2de155f629a9a66a18b0254862557980726882884c70922111d962c98764aad308d4ca254a98a4a52a21dcc59907714a6e129929aa4631bf491844478c1a111aa98c31105d5412617e9048aa3f07d4b7546c58e7e1b1286bd0d701d53dd601f8f74a9970974b87492984d624a204cc0992fe9492e29e924aa98f11a407554a788d603aa1f5c4df07d54fe607593f8800b0ea40025473819e5d4aa0fc4e72af14fce26f93f28fdf047c3f7480789b2201a9d0c53b2c1d4db629b97e6a6570da4bdf43b980720ee2994c76925c74e9ca445297827e0832908d2f1093944ceaea81cb00ca4a5a830c5292a3d3fd60a496529fbb54c43fd4fad807655027b4c03b25b93c2e2cc9621034939ae903912503be3cfa6f2c593242931d6082927095b34b8c30a4a19846e08f47ab49c985ee0bec89443c38a7a0f0a4ddd57d238526d623f91330905268e0e981cf2375262e2a08358930f4184811497b8d9237924b9c5932d0925c6277807d028925be14e90a092d72abc0dd8adc926f0d9c995492585820d141c7490781a26072462c9b5138520b626c84870a8a0f4c41648bfb4da48ec3b744a7897e4b3a18ec0a501dd03ae18e84a712ee058c075870f12e2007400b80d9117e0334462847708e625ec4b597b70b9e3fd2462c8bf001e007405e88c51e8d129e2538969063a25c446f852901a20d9473544a7863a03ac4b8890712ee22fc46f80cd283e529c32e811f12b66344253490781d61c3c2bf856d26465af40c48973130e1b8caff4711819e3fba1b9d211124a481218ec90702461c442a880eb0e1e15ec2bf856d12ee13ac0c297370dde0dcc4b4831d260a3eb446f898731a614d41a389730dc656fcb0f84d90d8e0424b00952d277e143429c817912de45642138fc0863b03ac27581850e1e25c418e944508ee261cc69896f12e611e445f896b118a572a18ec971131625ec32f857b0aea19ec075870f0246154427597370afe1c340c283ab063a24dc46f96cd12e624fc297810f33b90c76091855109d6) (q (ReplayFast.packedGroup 6 0x52fe34494beb40f025406d59478b1a077c90a53db8a7a4f6abe4c4e509a15c362d081fd0bf95a5e3b08541017951560f5969e885f13fc2809455085d5a26d3f90c0ac7747748bc828f22894d3e39d873d269e58eaaecc7b10956681aaaec4f92b0151468d391339fde434e1429144a14f0a048654cd9af52651a2e4d0d31e1d12f626a94508847049cc97832487db33648998535097a1cac28585c90846351c64f834d07da35249ef90a687db172425e84231a8e33648998c9f069a14d428583ed214f351423884771a8234fc523955d277e2e8a1f6c4bd084625a439d89670b92351c98686fd193e1cd41aa8cd9226614d439e85170a16153ca058d4309ca6a8439485852bb20424b8683b106725f246139947214e5ad4d4e83db1a7a35041f6806d148d576625e84230b92351c4b4873b12ce4c342858cd92266327ca058d4309ca1cf437e9aa10b0a0d3439a83552bb2291c69f86fd0e52029c0ab87b3108a256c69e83d7353a421c80355d9897a108c2e48d4719b244cc64f834d0a6a11d42358a471a7a35044ad8843108a20843d9815b09fe6962211c33708451ef62729aa088471ef466c913308465764364834d0a6a147428597b9330a2eb40a496892d2e35cab44c51d2f72142ccc28bad0e761cd4d46810906525a2468255d98a1666146bf47bd99b244cc211834d2bb20cdcd4a873b0e6a142cd438149351a0424a9983290f621ef46845a8f875a03acba9867508c96a1e28e97b917615766211913319b21cac9ef86e528171b3c99046e5866e35da211c5c919b244cc28e872b0a1632ac19b8cad2f7266145bd8ca90a9205241858845108e20443728ca70846328c235833314463294604847528163282372c51d2f722dec285998519520524656830b108e20f442287b309ba1cec39a851b351a0424aa58329066602746478c090dca548c65049ada96a328a2e4c5c9097a576464f483586d6323a2e4c8352266336425e834d350e57642e48d43351e26b46a25a8f82920d3437e8a472e9e509469e87b108da54246a045c9897a33648998835350e5764278896912ce1cd41a686fd0d0e1cec39e85170a16153cd508585351e497cb5a8139027e0ce4cf187230b861724ca38c27253e4acc4205a9d8dfa145c2a783d72d696a3e0a48d4527fe2114b8c5a87b5466a1cd479a9d17596a3ed479aa3b50e12f42858ba3277e3512d50d30f0dbe1ca2d43ccd922660d3441a8535097a1cd4395850b2bb20d5485d84f10ab2211499287470d821b3cd438d42b53f0a3c8405a9da6f220d2aecc3371069508e0dd9145073e44d241accd9226614d425e873b0e6a1cac28595d91a92327c364834d0e8e22843dc8835281a350ca118ba3353a4f7c6a25a9d89c20614d48c50b0abd508e64f834d0a6a0524a1155d999b244cc29a851d0e566a446569a8f19521374bdc8b7b31aa2114427924d264a1ea4d4e8ca70d8e57643a381552c16288ad4ec51d2f722dec0a48cad09ba635442287b30e761cd428d850b351a0424aa5809d353a3284372da8d0212288c9ee8ca326de0eec37285a308996a7626e98d509ce211c2859812b5374e746475a9986663022d48ccd9226614d439d87350a3a1cac285834d35225ee4cc28d7f175a1b240a4874711421ee441a940d1ae6508ea119a8cb52b1cac9ef5a918e761cd428e872b0a165ee4d489a94b52f2ec44d68d76b52b0d3429a872b0e8e1d2436086c9320e188c5d884e71ac205249ff936f108a6a4e9c78d54b5230d3445087b927be2ec44d695331aee0424d46513395be33648999a91160a6a4c19b8b08b52761c41948af0b52344ccd47c50b33094d5e0849356af931cecbe45a8382720bfad3fc3a123b960ce06589d4a26712f457d4cd98e6a2c2c28e91332f723362899c735226612f4c198d4ab4f76a0c19258338e6a142ccc28d80a2671cd48998bb2a61f167c2ce9368a26744cc66c832930661cd4685836b0e6a4a7c9875a7990860c2ac19c73506ba0dd419b930f8292362c68584dd28f649ac42198d4a267336419b913292bf0cc44af513d87562554097970ca267336439a83291a161cd43ba8cd90a3a57ec5d98d8b02921bcc3f68333186142c63668d8a99b312f439a8d4a966f002c040495b8a524e3a25ec73512b612f465747739fba4d8225ed30f12b660e439a838706aa60dcd3c84bd06f642c44ad98390e6a0e1c1aa930f34f2062c25ed83734fe1cf428e8123097a476c0c09a7b227a2cdc73444bdb06e60cc85d877334fe146c0ba913314a23fbc25e80cf08ca3362c19c773217644cc1c684d3306569e6987895b30721cd41c38355306e0e1cd3c818534730dec8ee583786be323a899c5170a9e4774d3f817302ea44cc9a9530fa61e0cc44ad8caca61f1474d1c94f90662256cc1c87350e761cac285818502726a346549837261d68e64ad983915be2dec0a493e514454d4e8f88fef24830a7c8a25133a5ce44ca7f4c17306f5256e39a838706aa4d4c4ad81390e760cc41758fe90e6a142c19c994732f13fa627886fd0e761cf428b854f0e5204cc4aa9a389c0338040c28bea92b749041a18735070e0d544ad84910d9e5d6259bd1db34f63fa489e81ed2335256e4ad93530e6a1cec2858b36aeb31b9c8f94b3782726a346bb495ba6a6256c92083430e6a1cec395850b2eb21b241c687f5264a) (ReplayFast.packedGroup 6 0x516c6bc5aef830614a4b3890c110864ceca5b872b072a4ce2d76c341194d6baed738d4302926bac1988d770616210c9359559149d6baed738d431a0660ac6535ae7b5ce6ba61948d028ddb03443765ae7a89e49ac4218337061635daaced59d34016b961998c2aa6034c04a265ae386ce2dd2d6fc35f03766b7cc075ae1a7aa06ecd6fc7f30ff66b763f59367281e155a671cd073056338a993c365264d6b6e1a0834719c96b6615787c4b5af5724d6ac21921c56b4e180958cac5f58bc1855ad18a3a4b02d67c84531a96b3693595589cdf14a47375abb887e09e2b17d62f10855e5ebcb82e4b4c302940ab5a0b814a0d240ae599f86e2667acd7c2ab1f31666e1729999a6866982b26d64d1049658e06080a51f5564be36085cd246163ae33082b7333104361a0810ca64f229c1a09326895f48ec25753e582920d049f258bf9cba253ac59d92f25ce1c32b11c321063e64ba999c53709c255549879a948e871cb437c811f06de4ccc45488ab264a4e143a196230e91527e1e9837101a2527abdfd65b2f7e5ddcc5958a189c2592cc369a94a937198ca4d577389d606140918144aaff55fc1dc4931aee624c2c1cc43f2d99608eb0e8c9eafb757ac1378c0298cf0114cb14c6198ce3182bb9c19b032a0bfab79c34330455876c1c8caeac233cbc88781df23d558367d591ef046245e2886d3090eb93dee7bd910d046608d47d4510dac1a46927bdd10d21ea08e47bd55efb17e666a714ce2918051dde273813b2c211ad63bb86b50e19465e1819196a01f4334181900e8c7b18f432190e12706012ca329576abd3492c9b555c19f760bec7cf512b80aa16d4b0e50f39f06469cc758f989f073e0c8bc82391f19439e873914d04fa44aa873c27b05064602871d77321c65f6c8d350e3ab82088487b4db5a1c636d487982210476439a879d0f3045e437a6dad0e32bde09046da55cd8122086492d8760ab5756acaf485730bbe1ba27c8d5cd03653dde7d18f9104663ddaaf4c3330e4617fa8bbc65d179662845ee517390aa64fc3b0515b8a7e1cdc36c875e9f17006cb794f89abd23e247d4822322ed3e2611c82211f153e0e11182211f553de67bc8f831f12088c8ad4f899f0645cc11c8f889f0708ec11e82251f05650e84990a504fe3f4a80fd01f202962be2449a0ab14f62bc8525769801a007c08c57118026001c08c5689821e14bcb88940cac57139cca1509fac566aea847c3b308593dc6014908f1ee2427a847c029211d3dc610f907294333dc450c9073046a3d9a7b8d067314e3d727b7cf6f1ee1084e10997212bf7025c0bc521ba4362deccc58cb1067a0ca41ca9acb2d1151ee0a38501335e57ea90dcadf07420cf45118149014a5da46539259195214a40ae87b10f6649ac422921b28f6323abb4c1490a5e05743d8926b2436323cbb496bd19515da6297815d0f662114a3dd671065632b290dc149243651ecbb48cb0b28714fc9be994327c5129629f84a4a31340bc11e8f4aa2c7458c7c5823d23113d367a68223046240fa7a6cf4d044a3d4ab8dc215042615a4b8d5ac1861634129b4d94326d1619610f822522494b1e10f82351f193e56d6090f69eff183434e92c69ee33e547b8824330c93dc67b8822b1efd6b2e1b68c8eb5776aec8775ac98c86030280fd013044a407ad63d26b34016b162dd85feb587006400580bab58345941148f98b57f46fcd5ec2431f316aee8d6822b22b95a1e0049686b5733df487b822321d16ade3ac8751246d6ac6cea9ab0ac5758ac889821f22fd58ae112962ab56b16acac7547d85d60ba42bc947c8a0b1414288875ab56708ac81f5ab198ea147a809d033205e08dc8095aaf814a655ad56c2a52cfe08dc11a8fbc8203004c080956cb55731fc1628a32874743241d191beb5534c04ca744a7894e5112c84c05b01ba036c0a895fab1c3002c95e51c980324722a7fc11f021e53fac6ed909061561e62a098dcaf2b1374a2654d18f8e22c493a4c2385a20e64bca94d118460cacc3c971298470e64a6882d118465e52a79c3ed284d308e19496bd10c653cc5ae836b18455346bca839905a20cdc194971305c65342b89cc1d06da30caabec2f1215d218eafd850d277d1e0e37e83ed0ef51bde28d877508c9181e327854131c1151e2c78862895f0da4a4986f50dee12bc39685470a6a052443e98fd2e26680c3df93250f0655f4303858f047a1094431571382925c4a908d21124355d2e08f974ab0ef0fb4bff54f38e1e53cca68d4d1185953ce6048c31183a2d445599811184e062429a86f30d924964615810f29e553466178c0918621374b28884730ee307220cc53d08313206cb78c80885f188c2175463a6a2518a8b0d36f25d61b04084948e8147487408788450f66028a7cacf6f21e645841148f94a89314b439686f10d8e5124ad9481f814e1ee440f94d109392dd61c787f30ff64cec9b38b74a8270ad41af9412b54f0ad41b393bd29296a9629a80a70c4610bc24e48058b2269644028630b0f732b41a08b08872f0e5c171522382924f4232dd87b0cb517be2f79222b547672c67d836b17452b264068ac8af9714fcbe55aa1914e0e32a31c4ed0dfa518ad4ec6b92a61523e29a948eb52b3c1c93f92c2aba70d04087942524934924ae95a8787424292d3fc05b08c2681ab6ec6892db969662c880330769))) (q (ReplayFast.packedGroup 6 0x12442b786eb03320654006801b002a0e1c9a88273017a11d404089229263066400a872927f21a7435285070eb60d54ab689308187190c3228755018657ac406535183320654006801b101a02ec7b74931833206541ad8db51261085677683ed2a361e0c19c867501d619c427886fd261a1ca49a886a70429268e34196312bf50856c9c838706aa494c33683ed2f5e0854d8896150d060024bbb4215842a5aec6da8c03221e268c8a2530d866203ac27886fd0a9e17c4391930d282a123409082e8b62b033ccf05b13827e42eaab6c27118ce09d2090c013024255b2d88c2712f7a09d2d87c34116f56a3e1d79a8e982b0ce460a580db01a1272921c14924856116c228a2a9ddb3bb41c3878309226b34b9e55d9a96a3352921d4252bb2490aab9c5732ae56c360dd9134b6172f442398bd8b60b11a46924d1fa96a34b4692957508e6347ad66c4f10dfa153c09199bd030a4efc23685070a1a13440bc83fb19025dcac06dacd0f613bb6d82980d1dd967ee1988d06a6eb4dd4a8d4eedb54a3bb452999fb056a6c1ebf89470b3f732aca058d86b01b6c1426a852f0aae213c3fe9b07059a603419899fab60f13542978557109e1ff4d83947106ba0adc1c79b098682288ad83ca232816295ad82c33136065474a388f97070e0ce492982df226a4294a10810f32c16c0e7cb838728660d548d39afd86720b7ad78d9b335d349dc3b25ae7859a0b245035aa5868232aad00c3471b0d6036c069470b3f713542978557109e1ff415b9939071e500cc1b940b1a1566b61c38355217664e61c38341304564be28c8178b03714340bc573d86620deab95d3110a2e16eab30c3610f8959161c9948f0fe9564e1bc8782a863033ca1855738af219fa9fbc64f27ed500e15b9402a97b0adcc9c544386820d1c5c6543386820d1c67653bb8d8221eca21522b81a2564a349c6230fea1fe4992887b2e7a64bc34950a1a77e1434d454df9aae603540114925924a1fcc3fa933b0f6652dc28084f502b9359e334972b297931de3c38d74988b198c43bc0cf29111e1e6bb80d91ace4eec3c38c45149e21dc63b9931018e37e42348d5b24561e7c3d2933b0ff266b49aa8d309bf306146fc4c77aeaa2fba43bcd6727761e1c5278c4509d631dc850818508d24c1443b50a197321bcc9aa87f7107a4e642368bca98ef359c9dd8787149e31142758c77030a4c1485088779ab621dc6bc50a19ace1e1c9dd8a4f188a31dc6f9c539277d31de1668b9917ba50bc9aa4c45949e0b349e38d028f0f4eec6b380d918ee293c166878717560614236832d05be3114300909c8f0f31dc52782cd28661a046f98787030a4284aedc32d05bd1e1e52782cd17de2f741b39af10f0e11cc6ad54339e2a2eaaa17c663285e64ec6ad542f819e198c3f98821291250ba63bca4f18ee293c0a495590f8e35ec45899ac98ef50cc29d93cb0e6a0d74bf2833d068a1d8463b864f2b5752d46ad5433b5b65f92947c149071e4a3c3fa542f88e62f2a947c7b308d24a3a9f3c1bb281e50e29ddcd671ae60c2c42787fd056e4eea99ec14906e250ba947c49d1ab5452e15b946690ef0d1cbf994333549115634b887510ee2084992928f08a9359e06c8d429a9f0d1c9f340d981b22c0a435c14934026bf201ec03d10d602024f4c1bb22951b96b30827081b3606c6ad8533267a03640c18d4f1ae65914cc58329149e35ec68180a70dca0db437c981b1ab61374aed8f6d13d219740608d6706a2191416a846f0eba56ac3585645866e5912ba2d367327959166bc981b1ab64cf406c8d770652340c3798d4f1ae6609c6534d4fad7a53b423c83291af235ec6a784711a061cb4d8140d9a67a606c6ad8bab35ce35cc0c48471149e359c05380cd1eda03647e9547ba69a513a99ecd752c8a606c99e96bd33161b946b98d7b149e6bac423883d108a1ecc421933b1ab6029c29984dd28f656dc0ae9ad3194d4cf6c0d8d5b1af2188cb22933d29da0ca46bd8d030df2293c053866105720db4ba2948ca67b35e46b999fb1af6198419b933d1aed67ee6b98183024614cc1bb817f018e293c05382b933f5228e451815eac8b606c6ad8a4f1aea2eaca5a836b35d10366046964501b1684e0039a12b4930dc4a5a4e09814e14cc2099983349137e634090cb1be737e433486611be537e66fc8e08b6074ae46b35b018dfa6bfe7cd860e8fdb1be43f65afd97de513c6985afb88ca142428d875eaaeb03341e99574a5c719a406792e2b31b14d41a686c93319606ed1a8421185635caa17d9f5285d4d3e72e8faaa54f4d3c953474bb1de606c3a55af9912e63bad7bd1a7073a4772994c65f26516bd6b4a993f2a35594e29a98ef279a594ad79c5cf29330f4c15c9498b5e32faca0c8bcab5a31374ccd54f9b5a253e2d75c5290ab16b962a083510c9e5db2615cc2b16054c7e98f9590a8030fb4a8d4c2b9856356a9ddd467194d30aed728d4335d62eac6158d770616213c3fe9af11a0650046bd945f1af20d1c9dd8a4ea8030d9ca008ca6b5e30c2c42787fd06be6bbe9ea8ca698570cc4d728d431a0614a45279adf067230aad72c52935de35d419b8d7709ba155c423883d35d21374a1c9ae4b5df6bac5d58337065235dc0c181231a066bbc6bd998b06ee5ee46bc817f0a3a3c9c1998c2b194e1b9c0dd86c922ad6bbe26e836d35de) (q (ReplayFast.packedGroup 6 0x2f5c3ea8be0800b203c3b78eef000a0524c3d8d6d059a34846c284791aaa11dcae98d60895f0da4d0198fd01ca0b342578168800b203c002941b25f90016002880f0ede12441c386e71c1a61ec1aa8185339e42e2706c76f1c194bf63b78bb09adb00141b481491dde203c3b7852f2e2e617c06680a71ada11a46b050298212055a777c76f14a938365c592fd17f934ae6958d06901f203c002921d0ede61ec5bfc84f0ffa2dfa690c76f195934761578c99865a30ba5bfd3ad14a9203e3b78d7e800b00146c6876f8ede32646908e0d08ee203c0a48b7f06825c14a1287b1066249ac410847908e233fcae98a3b319e34725bfc80f08e20cc423c81491942329464799f7144513e66628a2909f23332407c477101e11e41a0810f13de2e9c5ba8ba4901f11dc297849113d62e04053847916fe4fe423884d71706203c0368339169938366908c99000a38340a483691dde566ccf8943c9ddf38346549705247538361989b0f2daa4d1c5d64d21993200141988bb51a1a5c146584cd7868e363a612d70519ad2da60a48c251a4e29146908b69093932660028e0d290e0cc419c90291dde487442787fd306e0d0464c8393058e3072777d6972bf60ad4777502986720cc4a43941b02460e1cc418d832ca20df415a83890fea1ecc654810f185a50940a38d0528ee06040dd81391cd240a25bac0a716e960dec1b980f181160de1b18c8eaca30d8c68254878662521a539c0ab14e54c761218f5e9c1b1dbc2488e0d18f7048c0c293bf0a1a05e4238847919025dcc19c8c7a9c1b0014706931d1b1e32bc64c83311a154c7626a940b2ca2210c99d931d2e4650f298ed40b066260dc98e543d8662323a706cd811b060d9c1988e0c940350f45004b69858e2da492457698a320602afdc35f1a19514e1a093aca87b0abcd7153ad86ce4d8297cc35f14893836a1983391c1a304c15792f8a63b33bcafd8cf8a5f333b4c8c8c96a49301b4a624c1589ae569a5bad24902ad24de15a8b748edf001449b876f2ed232ac64c99fa926f00141c3876f126e19841b3931d0702288c5bd91ff0196647c7f84937856e0cc4a1e476f926e506c9d699fb28a600149d68d89243a213c3fe8c9918da30521c5c38b25f21dbaa29cd7d275b001415b945306ce4eb4c418d2b2fe3043c6545453856e14bcb4b8d8309aa4874c4f884f06be1ff4686832f28a5566637c9598afd749d497c9402aed32fec67a970533f5335e90f8cd6a87b5a5cb6a838f0fe649aca1e5697868232c2b22c31d0cbe65343cf54879446296464c8a36a8a730cc0868cb0a87b2ed49138d0ca7f3675c5c04a1586d2686249bc9371b0e24dc0028d8906ce383465544f989ae13e249bc005126e363cc9c8d2b021e32ba4b7d411266924de50a8347126e00149fc896f20f75f945da496f859a0e1c198818506fa64c4c8f833905be39a484c896f20f54fe60028a58a63b043c98e532189a24b9ccd2531d868234aa97ec3671c1924de1988005126e00146c78d0b193232ba49bc9371a0e35f490e884326765c8c6c44937a5fa4874421933b126e487442787fd068e500c68652fd942a360a921c35f26c148ee1988d049c1b0d1c29786cf263a569a699c369095612a40b3923b326534ae15b83670186621c1c74499a8a61262675c59b272532660878bf18682669a50ac72d068e030a3d3c66106ce1cb450a40c38cc20d9c50a4005818661ec00283ed1a661e9c2388bf10a76506c5d881492e0a50943d88c990e124f2cbd7835d0eb61b049214c99b3b22904a428d2a8f4f34cc061987b0f4e0524a1287b30fea2fc464c93cb33a25fc264cc0c31a661e9cb828d0897e3030cc3d8d330f4e0524a1287b124d612441b295591396490a3d3c0c3000a1e9ca0d8bb08f4f030c5d88491018634ccc3d86e7070e0d540028185320e42e2368c34113f22e745f08bd706be0ad406783890f4e48a2002c0c3000a5da4699834109226a5a229c3d31042521a0a5c54100af4fdca1e40059a660d04087812317e2030c2978c992ed2135490e8883248a210c422884f0d821b4441087b3249a1ff43d4942502ae125c0a384ff0296027405283b133f235844be8c7d27fa181c6c283e3059a119c00280f11ada015c2294c999a662fc40618a87243a213c3fe945f25fa29025f8c0c32fd6326467583412fca2fc2675ccf730a22e2a64cc3ed25825fac0618c9919d60d04706940b2d2e4d1a706c341021e383436782b52c8933aebf580c30a5e33ac67b84d5068e4fe2699c0c319593266b048c99264234ca5f8cb8b17e2502c5fe57eb818628c4543940b151d29b6239846914da5fac53d5b21afca2ec2915c77b06ba48aad8fc2b7055e315a6fdcbf733a2645a6ecc46908e637ec3768dd8b63b358423984691aaa31146b656a3868e362a326c64d2d456c6e0c290bab6330d141a38382b62f0ecc5e759d1856e6742bb4c0c31afd5a5e1af8d38abf70d1c9a3541586be3422505c2b5055e282a9fcc35f056a627a859c3ed2581401e0a48bb09ddb2104bed4c0fa00e42cc24990b893ff1df439e995892634b3c31c93ae92472d344ff8c0d1c12303a10ac03b202e02f2061ceed067213c437e854f070e12441f687832a3619d492982152ed2671449887230d4e030a2c0d69704ed030e2c084910ade1bac0cc8195001a006c1c380c30b02) (ReplayFast.packedGroup 6 0x5b3497583b107de2f4a228c535068e1cfc29b854b25863c1c08483b113da0b34afd8937172e2e3c1dd8e0d2fe61fcc3fa87f710421ecc992881126fe055ca0893ff0e920fbe1f7846917c90fbe1e994b108a2038c34483ee8d27489c3e388b1305649d467c44e5866204343498057000a2eac6ba84e535da293cc8282cd0292645cc1a928f1a51139652784e50e6a5f9419e9b19112656aa349c331021a015c0029adb0d265f94527469397322fa45f683470d265fac5f7469397d20d1c37e83ed0f061de41ae838d0cba0d1c15b86931ab611a4527942f17b918f637e84e91f3644da272c3611a05043602b8b61021a2444198942902121b7429f89130a5218f44538815120666ec4b184e4902b052429483692692280439588149207229ca148109193a255c979833d16e518f6a148109114e240c1a084e5123a669c48244e5a1c21b7419c928d075613949fd853f272250a41c3863d02724f5c282851b0a3a5dc41bf96d512dd240e453942902122e3c4818b7906c62dcc37c833d3159244ea148109114e2eb4bea891306822e1c4a3496fa17e41b417c90a8928f43841d594290212139436e93fb0a7e4e4469b89c525e618f429993d72bd237a2489d0e1075650a408484e50dba4fec29f9391128e325c5b9863d067a4f5c979936b0a66492c667491196c2043402b800506622f9c2948911349e6414489834112de2f9c4889a4f122660ac69849138a523254c818ce6922330ac2948b99170a0d044888bef06c63f741c649119222244ca8e994b28c645da5f3cce117ce34bc1a0922724d61fcc19c9405189d0436198810c92df12c41c6410d80ae2d84002810d12de229ca14810917ea5b546108c19191d30864539429021230840a499bb2b4234cc6554c21996260ac6864c19868228025fac8a7285204245da8b7b17e22e424b7c8a7285204244b79897310662146954b87829257b4c56496f97362e1c5f88bf4914f4384a1486dd09ca12242a786fd2a3a64dc394833902620fdc951410d983225bc2948c530292641467188a70ab2210c9359227192a043419c8c2098a72e645f7836318a53066a38835d1832314c0a4852919c61564421926b244e4c9c64a4c538a525c145c24c19a8e20d746708dff17ce34bc1a08149194d27b64f689fd13f64cb44f54bf38a524d349134b6186622d845f9833918a614a4b5084b118aa0d0460c8c6d1935315629484b13225314e0a499c318a61fb469a4bf396c2052402b921919ae0ce45f997d51a6e6b6462a4bf38a520524b5b9aa08bcf139436f85e70e512d86198805724322fcc02b852928860ce45b0923b25562e7c5af81bb24654aae294872d2a8d48ee1b38b61867214a45c78ba116c25adcd705233aa8e0e3439687f30ff66b745cf4bf3970e2e6c5f9932d17e948661988d7897f72e245fd8bf9265a341a706cbd3265a2e525cbcbdb172e4cb45c04d79870e61da1e1c117078535be64b945719dd329e15b87c4940354ccbe187b309566b3a4b7cbe71a5e60ac670495b868e523a02bc0572836015c0028185266231ec6bc9adb2ba66b346bd44ad8fea4eb21c5d96f2465052e3d283412ca1015e0028057071612b45008ca712de052c1a0943c8297329c1989429021249144b78cff321633f40a5895a92df50a408490e107621b7429486f906c62fc46b7833d068a316c2ac8843108a4ceca7d933512de328a6b7d429021262b2653d4290212288c5f89886940312b45278c2b327a213c3fe9453194d25be3959878895b48ec6b9942902122fc4654438b80ae00144b784e51c1a14a4c9c8a01095a048c90c83671a160ad4380989f0952136c1c58d57229e35ba90cd93911a92806c9c921914ae28dc1978a00895b12b41b199390a5232bc5f893d5268a04243fd8d6325d64d9c9c78d56895b0d8c25682e7265a243c65184db0d824dbc650521994ae4cb45114e0d80ae383491d490f8a6a243a706c30725f925bed6d8a4f1ae630ac0a5993c926f0d8c4b7838e895b0d1cc9e84ff248a21141d88109264a12b425148bb866222ea46ac367126d052e0a5884e901f0b34c0347db8cd26c520a5c7fd2759015e00283870fb6203c02b88d50a525a5c87083b114b213fc87083ab0dba13941c38989255635949fd924b26d6052a46ac387101e360c02bc0571c19203e6bd947106ba35cc615993d109e1ff4d7747db901e1f6c46a83311a19235640787db11aa486452c5593b27a491418684ff108a042428083b1264a619c3a352198a526b7c19c8c3289ff029cc9e830d108a13fc40c9218a55764546c448d5901e360c3edc7db32724aacac983390f060d746858c1d11aa67fac43c331146d4aae272830706721e0c955835d060e64e41c38355228a1f54c1bc5292e0b3f749ea47dba4762944a199b0306720ad41f687832a360d7432e867507121fcc3ed8c2d362a35a2407c0051af600144078c2b35b61e0c1ae9345a68a64f246ac8d50ff515560678554aca31fe41c453ff891213fc20893ff0a3d57ee053842f2a6d574e3d38d74a90f052ca0f496f8fe61fd499d87b312dd4dfe2868147311d4bf66c0937f1a093bbe6c486631ae1383639a86fd0aa2122427286dd28524384642872924fe048c1fb4d6d852245e2690c2912289203e0028d728fab323c0dd8c0880af1b742a0873500ad184630886528edf)))) (q (q (ReplayFast.packedGroup 6 0x13fc6f689ab13522f5c29a84ae89ff14cc0a58057056a029cbf2838f30be2ff43fa8501083b14d43d9932520524c2a1dfda250295030e0a5855300ae00140618c7708f213aca2284771b9e11c47008d5b149e37d406582b518210d5e05383bf02ad030e0a580572836030c1ab88c902960d5c23b841d25d6030ca0d96cd08d210cc463810189c2122429d854b0e6a1c24b8497dd0a3e170c08084ad87c200440a94357818621dc02b814b083a506c1c383570ede015c0a58387083a506c06188770a760d5c25684e12f964b0cb6684890a965e6419682df251a43e427f814906ca032cb8b44ff97fe2d74b84884107ea54f21abd6cd0756138429d847908e2522c00689032a29030e02b987b00ae052c20e941b01864bac23b835700ae12b41b3838f0ff221ec02b97e517ee198434c832d0c05030e02b814b2836235425680c306af2a24c7589f881870d9c27f838f0fea1ecc02b98eb01860d5c5eb48d580ae052ca0d83670ece11e423883d914f60cb44fc80d114165c0a464ca9113f21cd4384814914d9231e02b8e1117fe376c6fe81492ab25374376487780ae61ea3b7ca9113f22a244648a75118e1cd438481492456205453d44ff80ae5f945fb44ad865a6c7a20ec14b09c204e4a2243d980ae52ec1b383d90292032c0b487bf0f861ecc413849d1b9205f46f043d980ae1dba0a5c057029635fa1dfc7b3095905f633488768297015c0028d770a52052c02b891d09fe342452a83d930f632b420e817d1b1a0d8c9a293d51ac21fec9759367352505f6273853f26e26574a4197cb130625fc1c38735316e63040be88d5259e1fec9d79367077e6a4a20ec05730f6295427f814b083a2356a0a9360883b042429487f50ff61ecc9b38157271e029c6aa84751ac10f6602b96a314aa13fc29483d91a12505415a9243313e1fec26d93671aaa64f49758d6087b3015c6c596a314aa13fc0848057248a35846848529282a0ad4921989f0fea136ca4796631aa90efe273849f0246154424493b5077e05d40b8851f083a008c03d83d9067607b449b44ff80ae13fcb518d8b14aa251c46a8d8c928f42cc48e44ff923a139c29480570a7e517cc3d8a551b1a254c24f83b109fe3584975894692a7015c48e814b28be363452a987b0a5204249228d6108ea251e6aa8b7f271d247602b891d17622fcc6844937aa3e1ac248ec057123a2ec46c583651a3a629248ec5290296015c1c3987b12fe260c5d8890306ca363425899ff1931245e26d8d54922b113c067984e9227153438598c8896719a42594911a946596c139490f80ae334cc158d22920b09fc8bc49038e124b3c338866d0e6a3b74480d88b27ad22ee5f083d3179d22d602b8d8490d7015c1a08cf0902b1cd4bee8709024e139c642848928ba55ec3f6c6d9290d052e02b814b1b091b7e0939a7a8297015cc3d86df02951f1602b8a548dbf14a402b991514a91a4e02b96a28bcf4594147913489cb015c6c643ef80ae34220a5c0571afd043637e85e70dae139202bc00500ae04341f7814b0662678c36e86c108e211e423b886b0d26052443e83390dbe20543f68a0c8dbf052436f834119aa326c66f974b19951b7e1b481490dbe4844d4046df9a4a312416387c48d2721ac3b399e30dbe1b5c36e86c108e203ac23c847728861a4c45a833911760d8c4878bd116be01b4163908c917714cc5ca8b79173e2d3c036933f058e550ca6248b5972e2f62435d9e30dba64e445d854b06721224cf186dd10d60524238847924b211dc38f81392d6a5e6c00383e10b8650045b48361243e22d245dd9e30dba21ac19c814908e211e492c848908ee152c38f81392d6a5e6c00383e10b86500452292f9141e0abc66b87c4916b3d0c693486b88e203ac29b847924b2122423b84e90a960ce4bdf99e32f3a1b5c36f86930f7a1bf41f6951b2fbe1a9c351813f108224023decbdb17a6331c5f2469393da22d4272c6fd07da5f7a0a5c33108ee356c52784e50ece052c0a4886b0f7e1eccd76849c829713945cc814b06722d5a0a5c363149e11dc6ad82c708f22f2c5c2814b2491139652784771ab61a4c2728bef08e20fb4a8d8bdd0cba5242349c33d06826c64d6d853b2f8a339a272d21f1eb611c469443ef86620fba228c31b33f90fbe08684e500ae0fbc22886933412361a349c4511a0e489c3e388b12e4635e4c158cf488a3114434987bd102a0b3445d9a4b12060d04d048c9a92070da40a48a15071e04243fa94290f6634b424e9b049177682469d4815b412290a3dec1490a6e1bf4453878307da497c89e99e30ef21ef44af835d0dae55ec68f8a428d271144349985133862912349c347029214dc37e878307da497c89e99e30ef21ef41ae97e50dae22ecabd82b70ffe28f2228d4bd08a268243494451a97a489c3e1882706c2052429b86fd114e0fb492f913d33c61de43de86d730b659841a08953146655ecaec8cdf08e61bb466543ef87de1144d048bfa88a314dc5c48341122e245437e878307da678c3de835d0ef21b5c4fb865d2af62f7c15a80cf071264ec3f98bd5104211cca448bcc87df0fbc2289a09173d11465bc83411af21e9c5d043ef9af20fbcd048c0128865faa1f7cd7909d21cfc22886c1121e27b429a83472bf65fcc04f8b970fe61fd43fb850109fa20843d99325291e20440ae87450212) (q (ReplayFast.packedGroup 6 0x65c00d819503321a7c35186a7252e612c13993508203027c39a816309c2122423b84690dbe040468346df800a1bcc913811f1ad63d646a94603877e05240b186df1aca27b44e28a7108e2180c53f49ed8dbe35941df81490682603236fc3bf02c60d04bf289ec877f0efcd1289ee877f0d042708537077e13fcd1286df121b11cc5d346df877e0d0436f9a2517490efe1df87bd88f2283a1dfc3bf08e2283a1dfc09f142a689423f83bf0f7a1db639a876c877f2854d1280eb0682027c2708537070e282c1bd99cb056a0efc6b2890d316d0406b84810131ce5f7250ac477141f14dc505d3bf175d27de15b993306ce4ef24fac65f0d3221d4410933b159927cea7b96cc93db11dc51789c593ee04bc54649ab867a224cd8c49a983a24aea4c0c86b338d165601b85948d6b170435a497dade658724b1c5872db9257e1cf9a86876f162c1db495ba7d600124abd4090009130626384c092a700acca34951884e69624a3c061323924de2c69568923b4c4c002490f81b22c521e1c4e70785063e023818e91ab0c2c00240578e1e015a338c6710cda19d40758584919354743368671329603ac98448c788424e6a45dcebb1d7122d6296961e90fb04f4843487786ce6172369c1cd32cd16562ca86d290db065c837486b8e1e2542414c5b3297d207e29a8ff4813f027c92c476fab7a67340738ed8813f1dbc04f8185103e28cc09789fa903f1dbc0c299392fca2eca3b7c76f013f061404f881f1526300466b97e4903f027c52c809f030a0d1c83d47c5856a519a3d3c09330951dbe6a780048edb11e423884e108ee14dc2a584892e125f7433883e1000e0044bcd99693049151e0728ee2895f2e446808f5b19fd027e04f8479000a11c423b870f027214dc270854b09124b0cd46948b2aa61c0c00383e12d690fae7f78285234d04be1b4800531124f543b78a1e813f061404f812f17f22a2cd0097e4825f027c0c28a53068e5f945d7409f830a04bc04f83eb095e14dc270876d08e611b42a39a4b19be378c1a084fe8edb06140978005013e0fac257876d0682335ccd48cca8edb052416680050eda0da450a838f30921dbe08487f709564b0c41e98b48edb1b7c6ee44af8a6e1384a2184ff0dbe6c2a1f5ca9313f605249c58a32813f0d1c29a812f030a0facafd809f095e35942348473095e0d1c29b84e10a961b7c3b78dcc813f14d41a38185025e0facafd809f08e61db204fc3470a6a00146b28b810e5a1b2404f476d830a04bc00283eb068e14d43b686c90dbe027c3968bd28edb0d1c3d396ea8dbf001429b84e12ec90fae00283eb095e501c51a43eb8a6a00144f589fd0d924f3c99f84df112e27cc99d846d29be27d2097c12f07d606143b682cd0dbe4f1c9f28c9a8dbf0614002876d059a14dc2708b9f171a510c379946709fe1fdc5ec883d27321b7a3b6c9fb146660ac52143eb825e64e452b97e5030a04bc0028a57059a64e424484e12e120f4429b8b8d28ce13fc3fb8bd907d61b7e2398bd087d714dc27085cf07d51b464f79811146d04be1a38535030a1b4409795fb2fca2e9a097c6df08e60e1c1aa8347000a061429b84e10a961224387876d0b9e47ac98795550bf24b0c09785ba8edb2e94c088cfc8dbf061436882cd068e14d400287090dea1b24a3387f512b6042497586de8deb5f945bd46df859a14dc270854b09121c3c1c392c3351a1b0435c86df06ba0e3c3fa93250e8e14041c787f7107a60bca6b85cf30922e92368c00513de501c5114693b3960e322a3c53709c2335c27f8d6489cb604c41240c3a6fa694a002c0c3000a015c6bb43ef82125e6a1ecc2b5077f029c29984e50711052e0678be0818721dc06187c507de0efc0a584e10a8e511423c8471030a0f62061c05730f6052c1df84e1260a0fbc0c280c28ccb59643e9454780ae61ec45a83ef0f8a052c29b84e100ae13fc6b043ef80ae052c23b99d10a6e0fbcc3d9917277e2ec2061c6650f8a030c0a580570a8e1a4c90f84710da22e2a349c7c50a8e052c29b84e100ae13fc6fd45478186015cbf28b9c877f0efc34987c50dea151c3b680571bf65f940a5805717ae11c423c82b517c222ec414476d80ae0b34c8b876d17f9151e0a58547103e11dc435481f8a8e1bd40a5805708ee37ea2a3c0572d46015c37a87c5059a645c0a594030fe620842348be1019e198c23985468edf03341a3853502925fcc3f987f5319a54343d993ff013e1b049bf476d8a6a57ec5eb46f58f8a030c02b8b9d30a234e21f7c0c307dd19960618057121e2f5a2a3cbe11176115a27fc0a70a665fcc272c7f50ff610763d9841c895f0d1c29a814906d221f439686c125860424977441d903e539c0ab40c380ae030c0028d768187030c02b8d8b09fe052c78a84af08420d1c20e87a709c9107602b87c51b1a0ad41a385350296015c1b3872d275a1db43f987f50cca199c99d9325083a524c43698f112fa260405286f50a8d13fe061805709fe2ff40a4876f1c1e12bc0a58a8f2ab21f0c4138dd889ff0d1c27f476f895e11dc0a544af8186015cb5184ff095e030c0a58057118e38543b78dee918f04b43848379258220e428e873d24c206023b7c05714aa029c15a814b302a1274280841d3129180e1e980d1120e104cba444ff80ae6c843e244af895e030c34944af877e0d9c06187c500ae) (ReplayFast.packedGroup 6 0x1426e86d10dbe4e8c9aa9aa48dbf323c8a58d068da3001451b944d27461b0419e83410eba191462d46cb91aa213c3fe9939274628da342c3ed2582235442787fd056a256ca338c8e89ff00d452c88d5109e1ff43e28cb0892b41dc17c90ae87df29449148d5c806b00d48598346806b027c68283ef013e3e5c01a809f0c0631e404f9883195210661af800507261fdc41e87f50f661fcc3f586f3013e015c4038c7709ce14fc6be897527ce4e6427f8c2d1aa2357403f92eb26de0eec027864f021204543608157305e02742e68419255d00d6002809f31060e4c3fb883d0de6015c1c38355335a469c19d8139027e07b410381f9039a4144797914523d6443c01a805512a61f443c9807309be4e643658e0b0d9233a21f7c09f18f2027c682809f1952027cc41800500ae0e1c9d187f7107a180c15a849507dd180e04f8a50892b0d7c3798387056a0cec16991b3214a04fc0ba94212ff2099c87b830305ee535ca0943efa34e0b4c19d4347813e360a0b1c2b5055e281a097c42723dd027e04f8005025e0d1c0b186f1029222fc526846d335229221a3c163000a027c378812f029222fc52984711499058e09793f1013d0406cfa94b681bf14bc2998d5a813f027cd84812f068e0fbc04f86030e6a001406f81490202058cbee865d092913e622e867e892b1a1cc189845071e11b43fc98a9144d058e09792ff146e027e06f868700ae027c3c3812f068e0fbc368833d32821b0434240df868e13e436f873501be1c24bee8a530cba0d1c39a809f149e14ec080800508f211c423b97af0eb61b045138a2b092a28a206fca53025e058c1a3838708f211c4c0086ef000a027c52784d9090e04bc2a481011442289c5159227023e037a36fca5909f313e436f87090e1a0404655470d88f211c423b83470e6a04bc0a4810118e63334aba8cc48dbf0d1c04f80050da20cf4d8c8d891af6191423c847709b21d746ac8d650d8211c405383b3294235c2368d7e5025d13e609783470e7e13e41c19b1905822334c8b8d0708e2340227cc6d10202323c1a38735025e040427c921f067a4e8465544f9825e047c91380050de6040404f8cab08f211c423b84f91ab51b460978101013e32746738cf52d2e11dc61246858a5e001426c81492ab25f9493687bf02aa53ba24cc5cf13e9118ea5783c92ee504be1a3853b020204ba229c0c11f550d5e26c86c709310d1e1a3835687b3118c26885c10d0a1c321a3c3d9068e027c0029aa71196293a1ecc3d906af0d5c52b43d987b2114c00286c7068e05241b297ee895f0b2436f445387b20d5c08083ef08a63c545bd44538da20d1c0028453146e1b1c26c835f095e0adc5294453830a048c002847108ee4efc23c850d02f2031c51b86c709b251344428a4b149a114c52444afa88251321abc2b506ae05241b293c52ab10d5e2578357176512be1ec8101095e2dea37ac6e706aa47ca257c0050d8e027c02b84ae8dbf2244bfb46cb8de61072257c1852bf11076448871687df040465843d9813e293c1ec8149013e015c63b847718e6356a1ecc09f17560d5e0c299ac8203027c080891d149e4f94080c10113de506c1ab43bfb0364efa1abc057013e04044e586e706820e1c1ab81850d950d5e0808341013e0014527852f281a4f444188501113a5d5c4fd4101800a0d0404f805702021a1c3c397f330425032080c101068200141ab83bf32ae029ca0d8ba6877f0d5c04f80571ab631dc23c941b179611c46638bdc86af00141a0809f00ae0e1c373835506ae043c366904f027242e21abc38706aa027c6ad8bab013e015c63b86e7068200140c290b90d9211c423c8df7198e3742080c53908ee282a04fc1011446001404f86f1077e0524c93809f077e0da40a4810106ae32ac651847908e23284ab18ca486af040423b8caa813f040404f8387077e05241ab83d9361228d445b88b925fe288440a984487b30f641df8357059a4f1c080809f070e32c449f893d191e328c40a955b19490f6604f83bf02c60404658873513561bd21abc53709c2027c080855f070e0efc0b183d9145e28d445c847706ae1b7a1ecc09f02020efc6558cb1127e24f423884771dba3294651833d1eb50efe0808537025d0d5e3b6837a825f4efc5bd4101820204bc1ab809f283627ba1abc00502021bc41a0835713ee1ef21abc00502021bc41a089f7000a04041a0809f09c214dc1df835708e2506c5d48ba7174a14cc05384df29c21b04ac68887083a223a1abc3d9024e0efc08083410a6e2ebc6af81852eba5e6c084835687b30efc08087670682027c1c383d908e2506c5d384af2daa0dfc0538bf11f6204249b643d9820214dc5d78d07024606145f8975d07dd0efe00281010de211dc23496f71ad504060028341013e0efc0a483d90202180cbf788ed8d82678a301c35d2796246a1ecca5902030efc080814925f504061df810108f2180c236847314a6138429b809f0e6a05241a08489138a341cb84870927960f441ae88ed07b2377a4e2c34113d9180e08084791b1104061df8163013e138424486030e6a04045078a150202283c4e28a52941f11dc529410189c2027c39a8163091204045078a158eda5c24bee845d08fd283e0808341138a341c4f6d21f1abd271604f8163070e600429b84e1260a152c39a9065247e1b7e39a98b70efa))) (q (ReplayFast.packedGroup 6 0x69246cf48259b86371423484731b566bcc6ca4815800a11dc2388d9f1eb636aa37ac005102a26e437a48158292001492c88151a92351c52388252a6e34fa444cf5b1b51218e24e884ba6be1ec240ac0051a92205423c8d3c904b001440a813925d634f240ac4df279d201e0028345102a212c5338807000a515c51c48158292001441284771029215e0028d0f1eb63442425c149000a201c68c8dc306de4844d208d9f08d236aa412ca392702299a40ac149000a205468c92111b3d205600294571a1e3d6c2388d10900f052400285352702341c3ff95fb1a2211a468744198d9e50949e684188fff532432f95812a1612dc41388ad29b11fd63a491a68fcf09fc7f747c58cc219a46d347bdaeb63502272c4e108e611a452d84e514bd1e1eb1891f08f0b0db4682476d854a257c3a4c3a521751cc60028d428e3300145234347abf634fa000c001066e1c62151c2b30545000600083470e322eb419487311afe573c06c94cd19511cc61948d7f18f21cc46c18d051afa0db493a88ab107a4e149f38733866630b2398c3510306048c29f975d0c8a0b54caa875d0e720cccbbb96148e3300041a381668e1b19a4067972c87e3173c26f86f1265220941e984991022039c1f84347ad7a0014a0d8ba2823b1bc4b26409f8d9a173c38c4001823a31e408e8c7f000a31c43868189264668d40008731013e03641a3865709ae0d648f795a718d23192398cb6316ee30545b8470d86b231fc38686e718c247ca1a3c00518e20ca41a38c6e8e1b0014368d32318e110be21788a28d27137c2e7998c8ccf1b3c3668e148c071b3c20c4589800a259a255c0051a95106629a92f486e700145d1411d823a0dcc194816686e70dcc19483ef800a327a1b9c329000a2e8c0028d4b06620d141b983d9800a35221b9c18502c20d749a593be868b00146a6411d823a0d146828d831b0232a429a836d2a2e22a499292f50d920cdc6bf4345823a059e0028d44823b04740b38bb5068a0cdc5d84345abc60dcc1a28b8c86e702849918e06868b05845d94167868a059c19b8d0882cf0d141b9816707b232bcd6581890a6a1cb4a8b88a9264a1d246558cad0c4653f465143d983120db41ec83371b150f6629a83d92a2e036445486cf21b10f669988a551b0a0ae43309275115a209c43d948d36390d161b98345359632bc05086c706810d16378834486e734341a3ccb1068e0cdc6c643478de60d16a668341a64603620b3c12309d606242a582d5330a11e423b809f08e24c8c43185070a1a036423186e702f20f64640837313760a1c19983953381058636480a0823b00145d1837d2141046e0028d4681f75ecc79740a18a6a4eca04fc18524b231ea02bc189217500d60538c36805f47c47828fee800b015c1968005006a00bc60488d5109e1ff49f4402f805e00d604f82af006a2d4204fc005006a027cd878956813f235442787fd28ce4fa46044057800a2354421926b00ae489c6478005006a672cc1b4057800a235442787fd006a6c3c349402f800a0d94c1b400581f6015c04f988301420da40a480050de2027c997838d2e8e62b4bf784f50e661cc43f987f50956046c08e81090d8263ecb9d87b32aca16cc0ae8589005e02142508161123a25244a2878482c326c44d9878481430da4ce18149000a027c4df89c119da50cc48e8a1f31125fbc70184ab02121b0427380a126e6379a02bc057013e620a02bc161068203ec1a3832d0292027c0028057068a059c63b84d9123a5f4c6748c1306ca50d20b3c09f1952027cbe987090292049c002836534461fcc3fb926b107a059c25584b7120e35a48a783ef18a24e6462343ef824e1c248a7943527e6374a1a2c709029200d404f9a8f26320d141f78419123a0abc6094419855e313a1f7c09f06ca05241f7891d0292027cc01971687df1ffc6f8434586ca1c2498c8387120626bc425892a868303ec04f98548553466417b90f682c303ec04f8d81000a027ca038ca881f7027c5d68035806a03ec46a884f0ffa05841b3983d072105861b3983681f700d407d8345043a001404f836714a2058449240fb806a180c07d832d000a1bc404f816306ce620c1c9932f2dee5d543fa85011ad235f43d9849d08d6357207dc09f06ce1d9c091838701f60aa463c8ca906fa3414c4182b508320b4c8d942a9813e0d9ca1983ef071903ee002809f06ce1d9c1c3816307221fdc41e80fb068262244778109185a35cc1be82a91a0903ee1b383910fe64ceca5b87310e6667b43fb883d0fd61bc44a48945192e304c33399611112503c07d94d724ca1f9c2c4885687df001404f83670fe64ceca4a8d8085531fe43d287f7107a1fd43d9809f000a0b1ca918d5125d635741f794e3093900d601a82a911aa213c3fe8345342d1a169e88c7685530d1c01a855107da1a14368809f05520d141c3821d05ba0d4c84b8139028240e438681611f1d1c3610e809f00ae1b2cbf88c768da30fb415485512582027c1c3821d06a60fb41a286d1317603047d586df814a29ca368c005013e0e1c10e8353068a015c52880a50da23e3c84b81410d961b9caf891a48da3027c52880a503f232a41c3821d06a60d14cd68fab02726b0c17499788d97030429e96828d0b0d1c1f6805725820e1c19d44ffaaee09e201ac03509fe42cc34286cb11aa213c3fe8847107a) (q (ReplayFast.packedGroup 6 0x29c2174373800a27c40538bb886b7496c0ce4357846a41aa18ed0b5263a41aa0b6c21d05b903ce0ea90dc81430874454409f8ad6689a000c0f3065202840a4809f083200040b68a2d192e029437a94c309ea4f4a0b6c0a1013e10640008a5106e634120b0daf72175028607983370142027c6548419013e03cc6bf86f100021b7c10e80c102c2533406c4161813e03cc0b08001043a14fc0b6833306ae30b2050c0f30652027c528809f1952000420c809f01e60c740528bad02c21504079809f0832000410e81231afe1bc4a6680d90666139c1e1816d185a02841abc19f1ef90c760c183a117360db4412416182c20cdc0794161813e360404f8ca901e60ca404f84191afe1e140b0416d89ce4df49b440f3813e059a050c5510d965504d06409f8832000407996bd013e0cdc050411d8c4e3ef2050c31d01424c8c06c8189043a04743438c690cae199c10e80c10dce28a44e580ab1f7504760c4811d0cce28ca08ec189043a047432b8cd1145e18a4463411d831211e42388667144e28ac5188a290156572a050c31d08e611a4050816d1996337c08e8cf682db1cb4c77889711424cec3dc881f1462535451540a188d211cc23b831d029233c46648a2f19b6137c0b680a0863b062418e932301b2043c10e80c101be1b9c33389cb1f8202acd16835714ed0c761ad846908e6114c18e8a8f14fa0474537431d88d20dcc18e83291a59114e23985350e5a1894c77874311421ee440f83290e5a29043498a3a86b711dc229835b1515114e234847308ee1cb42298a6b293e29e2229c47706b70dcc050c3291a0d027eb5e9323013e0cdc10e8359043a658c448409fa646062410e94fd08e611a404f80a108a61cb4c77889706b6062409195051949028604f818908ee53f47028cf119e602841949aca813f0624234847329fa036424b8603021e062423994fd0a5e362c6ab86f1013d180e08795a70c0620bc26b8897179e372c0919504892f0624239847729fa361c087852f2b4e0d5c26b8dd488a76aac67b8ccb0932337a1adc9eb0e5a63bc44f887b0e961a6c32f8be10b9e2f22079c41900020874079835b08a6125c002847708d268243428cbd144a32dc06696448d0b00143428769149e043c38c833114711da60028373063a0cc46884685800a298c1b999fa88a7114c10e84978182125a272cf5b1b45125e45b83531f55114e229814908ee31dc2978005092e2894052884b02b9125e63b8149000a11cc23488a327a21a1418e8da888a70d6c2298477000a298c0028a650a761392229c4e1288a029440a8fab26ae60e21b9c14929861bd43d884f534150d6e10e835b06e6087400288b9117d0dce0028a47095611dc0a480050e5a594c6a340f388320004002837308a61da498a818513e22df45de80a50a5e043c0ab87b10f6a1edc41088310f4a207443d87bd17820b1407984971772189c847970711962eda24bc47308d22edc5dd84d707a6197c24b83e92a311ef6002847908ee2edc5ba8bb88ed3114c10e800506b61ef45be8bc5177a1cb4ad386030952135c44b8bb726761da445c8bc10cbe232e2368bba8f7b08741ad800511721ef445fc0c1116e195c7d388bf0c4a189c6cf48bf9b8618a46cd47bd843a0d6c45c84690f7922e610e8477018222dc7d54453b4120874002835b117e2f143968005043a27c40528453000a2f1429b84890a96087423b924b11722f0245fc537030a497a3dec1850246001445f84ab2fb2046c3de874a917f00145338a5f14c61cb4a829af891731894b2981470c2247ba1b9c373000122de00288b886e722dc1b98b6f000a06145be8bc313e26abc5de48b786e60874002835b13721b9c45b90b8917302940558a5c916f00140c28b7d17862f14b8e8bbc86e70dcc92c48a9929e57acc3692829147299452f8a5b023a298a1b9c18506e5205610e83528f3f08741ac4667843a0294b34431d8292033418e879f0f4263343d984f33415106665880011b060d1419b834508320364b5e86e72d7a199c10e835923e51066991834487b3032c7f7400180020cdc20c400187b231e420c83d900020ca4bc6881506a2209240acd7f2f1a360c40a81611b012096bb791dc902b35bc676471982921bd4a6187b1282110660b383d980021064b5e83d88deb0dbc91e43d987b20cc41a286f50e311a1600286851b811bd637a88151049218e0028d3c904b0014d248d3e902b00146a486f5102a11a442b48158de2001432f966d110a11cc9cc8d3c8deb205437a8471104a215a37ac149000a1bd242bc0051a8120960028f5b1a7d205600284771a8d1e9e24487a68deb218c6cd43d9868a00141ec8c9f0292001437a8a39298668243d89425149d1bd6002932b102a046cd208cfb000a1bd42348d4087b3001464f83450e320f64412881518ed20960a4800527a250944128d1687b313ac29d8005102a046c1ec8857114633ec37ac149000a1bd2451c00508e634f242bccfb30264eaa40ac149000a11dc23888570deb484469f441980021bd440a833700024c8c19481890831224637389cb23e5106637380d908324334657814927a25094b048825a9861ec220cc1490832515c64746938de21a4a40accb100021bd419b80010dea00040a4932301b24f446c648078b9e54e237ac3ef100e0cc41a286f5000a299c40a8dc3104a) (ReplayFast.packedGroup 6 0x3fba4add10f234e166c354895b043a28e24adc18f23c616642a986a9090a0f8c0ed802b2d0a1f443c9981d1fde29348f88281043245e21dac1cd00763ac475a83b523d6074c8a2813500ba050c04097bb07f60c8426845a9807616a48bc822b0b260ed48f5895b07c610048f18a4b034a47c43e987f11511256e01d85a922f212144ad972f01023fbc02e8d2092b700ec2d4917903de0b4c8a280bf0522256a1dac6af0816121201bc3b5006e4142439d1a7007660148bc88730fcd2a3e01d96e294fb159c0e34873a34e011404680bf04a245e413d91452c02199a37bc8730a3e1bdc33e44c1a21e3cbc7588eb5039a58440e886af228a120424285bf332613041ea8a7d09a12a2634496aa94ff1a1c35786a723d647c41f496aa94fb0c84bce43e787ce18ba53dc02713621c74c0e4a79a21e3eac79780270b4a0f8c355892507fe16348f546aba21e3cbc10e8229039245e48f886132cca5b2c3558fef0d0e47acb08858d0b66656cb0d85da94ef074cc6c96333365000e797802707c6443c1218a77234e03a40ed89730fa21e6c3c980ad000601c253bd10f04863cbc01383e300ae154c1ff91eb2c22254c3e8879b13623fbcaff91f10d125622538d17914e229ce7f78a4d0ccd29c61428281228a140c8f84a45948645e24fbc3e3142a16444a8823d13ee202452480e510d202247f78a4522f129be2d3825f1e7529b612394b894d724dc0ee87d10fa61e6c3f892a914b75ab47f791f1149b1a7cb0c43239d623ad41499145052e07bc9488e6923ba0c8c9734a4babfe5b1c4a44a49806667241da4a45881669fc8f5896323e121760f0885d0f225ab4038981d23e201547f793772289290e13d914504fe16fc0f58a07a5223fba4fbc033047a109c4a8927d016926867d591a701d200cc88795c903b60694b7287d100065b3a492c0570aa624948f589530fa21e6c4d88fef2bfe599485d91f122f25cdc50349258d5a249402b85531d623ad42cd96cb22f2268405687990f9a5a140e681d1228a4b342df84c10e4216f24d0c0e309023fbc23092c913ed1ebe8878f2f0066109c4a882431e16202cb0881d10f3a45144d892c91fdd1b0e88785990066069449b81a9039a073c8f591450b365b042df85ff06261c8c9c3462b9482015a2ebd1ef0b22469c11e803300ae154c23e85d71fde4aa43ce878b34de47c43399a1121a5175e01f805b2cbe080c040450383d25b1225cc5b904064eda212cfab004e469c074910f2b92076c2cc967301690f9e3049178829b078414091790c260fa42c596ad10b6217c3e58793126e656c8878fef04a64afa043c68700ae154c35786a723e2021c227847c81f3161c2139692810f18148f585b30b0e3cbc02b8eaf1d66175c8f19287221e584412189732cae593cac487c90fa21f4c29284251f02136c1f3883b0fe2210c423866b0bb24cec378872d2f9a12e428180f9010e05322ebc6050b66161c013842707d264844d0880110121ebc41d886910be19ac31585d70de2149c3619052924b0224042892522f129062a98484947b1694a784a3b851a47c251cc6550c26438a51ac29923e128be3339178945b431450fc28b23b9255e04e91ef04f2109c4ab4a15884e283e20091e2941745e4503c29723b927decf391f093eb3cbc887961103a2166c9c9914493db074c8f549dd958a01b459149c5a3e269fc7f749c1a2f207ec0f78277228a45644dfc2911fdd26ce14e91dc9363021407180ac935f0a6c7f749ab86264e1a4adc08d1fdd255e94391e2929334847f7494593e20ae45e0493f9a2a06ec61e492b87c611f2492d6651fdd247637c97469237118492e4907ae6e42ea407c907101e36e41658c3c920f2a14d738a6091ab0b4c06048cd817a024448248cb82ea42ea463da1f290122fe143914480af015cd8d8b04917362f458e436395f62c341b18af091534514451c29f23e122860678b129097212c57d489f95f6225e1b38b0c912365dc8f5484b86be2bc2417c53b2ed90ade15c82b713ad04be8f1812f1f551bd633086f4877f048c1df481d8c366562388c1cd040e08140fc81ed23d63cbc88791450b1a5a14b1998d880af015c3888b048f7b0a048bc47198e32032c0688a5e8e3327c40678bba8e2311c438c871081f7075c0e781d523d603ec88747b9819603444ee4711954a273406e87108f6b2aa455585cf15411e165eb9b1717d51da6b9b8fee8e970a647f7471981ba60cc7f746f5968e198c59a4693ad8e4512017c27b04fe0a04017460f8c2618741ecd2d30435015e1ec80570de913e6c4e8afa80af0f6402b8735160a13ac29d84f90ec115764eb80cd162513e6758855d2fba5c242e184f88abb6a8cd1c43d980ae5af4582405787b2015c58243d9953a2c1485d8b0716162bfc4ea86930c4647bc38c978909d63ac42ae83d923ba6a8cb84978309f3183427c43d98c4647bc91f860f0b4661b48f9874b059a469cb9b83d88e972c6c363890e8d272becc4e86928e872f441d98bec8e331bf42749afe8deb2bec349989d15391b7e5dc862317891b2e0f891448d372ebc6c483691a8d1a4e1c091dc8d0b19844f34667850247c2301c0a5015629da280cf491ec6124c7b54497800a14cc29a8d9e88a7407c809821f356510beb6f8bb882bf14bc9e4883710621eec44e815f0a025f4220cc5350c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a48f180b5075616943cc87cd126e5a140d091eb0b2e47cc062808723e21834223869d0b721d340d3917904f6451401781971efe1c14984916907ee5f5a0d3ceb12972158c89940878502021c8bc40c58756469c222843104de193c04391f10b72193435c99790e464b6a043c28d24ce3fba029cf2f234e443c0ed802b000610848f782371bca1f443cd805334e63eaa029c0030842469c8f7910f0b2608dc797802b03b637943e9878b332e47c402980871fde09fc9749178810f469ca5c960100af2c548bc4053800610848d391ef221e164c11b802b03b637943e9878b332e47c43e88809087e478c26691eb0b72015c3c9827112363fbc073805300dd015e34386a30c5e18148f840038006021c0d38a6f221e000c04381a7015a3eac15280570aa61ab4242848107f6072432b80c513c2276c4e8822922f25994b6585a327ea293c90e884910f65cd432e9afa818b069c00186ad221e072432b808700ae154c242840123c602b47d580c5045202a48bc96cb0b464fd48f98d5b2176124c09b9050818b072404380570aa6069c00186ad090a10241fd8481054a188456a8acf018a197434b974510fd031632b91f106461194cb885090a36031432a4323acca0c8c8bc41c9810e015c2a981a700061ab42428409049a45e452591f106461d2a0d3c087034e00fc00185a7234e101c54981b3039247c2203c087034e000c8d380570aa6094c53843b5836607260f488be834f443c8d380870006015c2a98ac51f56572401881a707c6102c8f5858d14d5069e8878057010e000c5628fab006257248d39a3323c61b0c31587d10d3e1e6c8f892a91fde0a04072d179145a42ea043c003010e069c12f937d010e000c35681a70b4e097c0e480570aa60394bc299bf23e2541c25f92cf080e0ed434289e0876b000c04381a7076a3eac2d3825f039247c40548b2b0cc22cc2203c087034e000c2d3825f039247c456a866115b50ed62d3825f039224b4022892922f255040f29a7d1fdd069e797910f0056021c00186ad015a3eac07283e314f2478c2cc8925043a08a435595fd22f2168c2cd966523e647acb088fef32b61e3c3ca87cb10061fc4cc881a7076e1b349c390510bba485c18985b52289039604380030d5a18aa056c2650181021e79791a7010e03947d580e9015a0ed48f581e107c6000c20389d110aa3e0a203c00300ae154c10e825314f629cc8bc43b58006469c354892f148902b679791a701ca3eac07480270006021c2d3928723c60ed48f599770b1621743cc80ad152605348f840ad843a094c056808922f10ed68d3800300ae154c354892f08f645e414091f1254611840f5894884d722fc8f840e5a34e021c4969179000609ac02294ab0fcd021e79791a7221e000c02b8553010e3eacae480e913a20ed41f189a123c60f8c1ff80e4876b015c4ed8525000618842a989d909b6155c24288450d52191440c932523d627941f48428810f3cbc00180570182087404383e3221e469c2a9895b01cb47ac5268952810f000c02b8f2f0aa6256c51c91ea80076c4c00183b51f563cbc07291ef010e0f8c2038fef01c6276c21391e307fe47ac3cb81cd25191e5e2c380e3004e656c4e7878f03ca1e5c8a289b10c4e44aa203c0031e5e039402b85532bfe47c420391eb0f5e07648a289472502282a3d7c0e500ae154caff91f1080e47ac8f78587010e0f8c00183b51f562a2442d880312a2478c2d6804d0f5e08740fc81b28f5f021c20380e500ae154caff91f1000647ac8f7858707c62a2442c87d901ca1ebc60181e521764514b9b89b28f5f03941da8fab23de091cb649178810f03941da8fab23de021c02b44078006039402b8eb11d6a07f43578a4107f2101c85d96b502661c84c634003876a3eac07291ef00ae000c043c0871481000e07283b51f5647bc1f180030f5e478a466d6312265175e1428fee89731a8c25c40e5919a3cbc8d383b51f5647bc02b855301ca09e477e91e313ee175c24240e5919a3cbc1da8fab23de469c11e80570aa6274456780e5084e28547f791e3090a11f4499965e919b0ed47d591ef234e08f401380e913b62744213895704ea478c1f183ff23d61a3c2c381e12256278453d914508de3fbc2d4c061340d0ed646691ef00ae154c060825d221e13041da85a88983030412e910f049645e410e85531e5e00ac26089730fa21e4c53f8fef00a60a648f886a7090a0f8c0394a7f8182087412e910f12e61f4c3f88593049645e4b3395ff23c647c453f8293090a45141f192c9151247aa466cacd22b23fbc01d88cd234d2b368d38b23125a0114566917896af1f9cb4f8666969f515458a46678cce469a566cacd01792c8e79791ef234e443c11b81db12e61f4c3f887d10f2600ac02b8553018209c404880bd008e2c8c8f88b4f23d61a3ccbb98d9303a4514b008fee969f1a8cc6984851fde0f8cc0e4b239e5e08dc0ed89730fa61fc42c98287051a45147f78b2323d665dc5444b2383ea4712495c44f12552c5613d9144958b469c01d8ac5283a02fc8bc8acd811a1f9a562c55304b245e414091f10d3e58643f34a938d3e540a548d2e923e1296e18c91dc949b16340ed802b0fa21f4c3c987f1303a296a51cd10f0b1a3cbc8d381db0056121434f91f1147a478ccbb96ad10b6217c3e58793034a607410e90e33222) (ReplayFast.packedGroup 6 0x71c0e1818d8b8e0c7c0a193208217042c8bc99e9005e07248f8410b805e01748f896651fde069c749924081eb49ec3e6818d075216641dc81bd0352124407a810b336241420d3c05d221e068401796651fde47c479781a703a221948a241a798060a7c36541a180ba47c4017800308420874132824d0c8e3eac8bc84250f321f3414c99e9052e3fbc8ee92c923d61634aa481cd256501768f8802f23de017410e81a1034e45e4115968d221d069e10e81a71e764a042b49145257e0ed20d3d1ef221e090c0fb8faa8343017410e91f123de00bc00184210342069c8bc82311f560114a6591eb0b0e0a840a681cd035d0a8693c81e533cd069e0179281034d07a60a683b5008e55020d0d1ef00ba443c1159179048608749a7414d9e5e06848f1405da3e247bc0178003084205348f5896310ce49ec0f482a11e5e0174cf4844183f6421412385ab0b5a47cc8f188813136414202ec03f03f63ac475a928100ba45e414c8fef25220204b6c812709de4b9a150c1e923e2000c210896310d21e6c433927b005e13348f182a1228a0a7ccf48fef048e5c82150c02f000610840f2928124f245e412e8fab0112009c05941e9a3e2000c210896310d21e6c43387cd005e443c4a98f2f03d245e414c8fef084a3eac15099e6884b00c495642a183de016cb1c84672e5d07a6001842112c6219c3e6910f12a63cbc01781e9228a074ccd9829f1f563fbc1258fac83d3443c4a98f2f005e07bc97096d910a63eac01882c3062604eccbc414d829a00bc8f881e903fa091c98b414d805e47bc0a68f2f04121abcbd2833705bd07de01d8402829b47c40a68fab054207dc8a242a1805e0a7c14e8fef0407241c8ee41f7a21e00bc7588eb5259207c42df8fef038e38b404280e300ce0194adf86af0bf616744d5414da3e200bc0a681e9a2f267a40e4d2c90e950536017824b029a069e8a2829f034d053601780e5a59207c47f78e2d06320a848ee402f829a00bc8d38003088a039401f85a7040608747c181b303d245140fb81c8876b0a7c7f74203829a03940178003088a3eac21e91e30882469c21081f723e21a7c1fd91eb0b16080c8bc808914920f8c2819145050a3fbc2308483277e4f02101c02f01ca07dc8f8814d0b4e00fc8d3825334fe06cc7f781e921a507de0a680e50b4e00bc01f91a7050245e412983b481cb053400184451f5610f48f18033005e469c210910f2b92166407287990f9a49ec8b386c281cb03948f8814d00061114ae48fab087a478c019802f234e108495480b31fde0224d3f917881cb053400184452b92443c7d5843d23c600cc01791a7084207dc8f580e5126d07de0a68003088a57247d5843d23c600cc01791a70842102c36180e58fa21e6c95480b31fde0224072414da34e07dc017820323e2140c0a69144840747bc001802f03ee080c01b8fab084a469c45f803f00ba07a40404425805e469c4fb8a0e806f108421f8037234e140c8a2827b22f2101e12892e8806f478c8f591a723e222fc01f91ef00ba07a404083e3006e08747b49a5e806f161c4b1886724f604ec01b4203a34e00bc0fb8203007e102c20391450bae102602d8080880f102c02e808087f7102c25c41f7a3de469c8878237000610840fb8fab04f200c41fd9145080e47ac34781dd126e595c3e886050c121e6c8f891790166020c93743fb8062469c11b8593005e000c21081cf1bca1f443e9879b0f1609ec1fd4407ae9a00ba1fdd2a9332e27148bc41f7a3de469c88782370b2600bc0018421087e478c01c805323d61a3c0ee8de52afe1f4c248878b0fe2158431985d90e7e1c3c363975880a7443c01c91ef234e08dc2c98053228a073c6f287d30f16665c8f8814d818a021ed3f85d680a701740fb8a8e805f469c797802f00a6053404340af804e0214cad871d015d0c8e14381c9a3e252e42eb414d843a000c210843d088a478c7d58f83005a03a40a691f129723fbc04280af0f3249ec26691eb0392434a0a6c003088a3eac21e91e3029a47ac45f85bf03d66524944408780a600bc7978087234d072634e85b90c1a07ac95180b588ce19fa043c003084210f422291e31f5600b407480b50f3249ec26691eb010e451414391f103922912043c1eb148624848bc4053805e3cbc8d38003084247bc0298fab004e08f407480b50f3a1e2c191808722f10c8e11e8609148647ac3479586810f108411e808723e20c8c46643f7850a58c47f74323ac623fbc1449a6723b9072635185b912363fbc86985b90b4251d40f584670bf9021eccb828712c616442c7914523d6478c8f981eb009a5dda029d1ef005e469c029821d010e697a0d3d7211fdd021e001843f1522478c2c88f2f0006108404391eb03c20686cbb84cd31ae2a22043d6ef03d622fa029d1ef005e3cbc8d38003084210fc8f18591010e014c8f5868f03c265dcd0284cc80a7469c8f7805323e25bbc0f5914525d2031613d9178810f000c21f91e30b2200bc79791a7084209448bc8609010e47ac34792990999021e017825122f2000c8d38f2f00a647c404380c5039a319a062c02f234e273c0f58b14810f469c0178f2f01ce2d3c7f74053887e478c2c88421332e219c93d8287099a45148f585bf03d65bbc128917904fe281a017cf2f234e000c2108eb11d6a443c01581db00a611147d595c9084a)) (q (ReplayFast.packedGroup 6 0x47bc00180050b3e3eac0748027047a0b3c3f1879100dd167e02291a7050a3fbc22095408b333cbc8f78587234e000c002910f046e00ac4a98c030fc21f4c13c80e70fe23fbc2ed99ef32ed111e8d382870d4647c2220c251018910ee10e823d046e3eacb77910e87cf00fcbbb42af80ba0abc87641bd87ce16640de8fab228a47bc001859f07ce16640de8fab23de443c12185dc87cf1a1c2e5870f0b32000c00281bd1f5645148f78447221e10ec2d291eb0b6a161c2ec885b107e200c1f385c714050f9e2c38003014a029c22083e6888f1a1c387824307fa111a2e5c599037a172c2fd8fab228a47bc001859f854a18ac123917905be167c611462b980649e405280ab14122814312859727de2832038c05500e117ee2cc81bd1f5647bc88782430b96177660182df074a308a2e5d1ef037a3eac2cc85cb221e6c4c21dc6871f5645148f780031e5e009c35791eb0b0e10ec16a8c0324f20294cbb912a8877000c0028a03014a300c123843a8b971a1c0018005048666cc2c98c030fa60b543c58c3d1882280c05396570c661cbc9ef8c0a8b3f0a3cd7b45998b32167a2e4c3a505bd171e16a9a428b3f1d2416f4599a28a167c2cc45a58d4a168484299e88b3f07642234599b6263cba2cbc50b0b9512e60918180837b12e40de824b05b5158e61f8005158115866dc8005167d06f625c914522f24acc0de450383a23cba25cc43b228a069c8f891ef0122092c06095af0176108488780470076164c79781d1029a111e35791ea88771a9ccf4406580ca17ea219d6c731a25b62212c5a1252910361ce9a2e87fb16d42c685d92c6655221dfc3bf0b910fee40e951a87b3070c0e280112df10efe1df81d303b23c021dfd1071e56074489f43b989125f221dac1a50a9e5e0c3bf84bf2f390c7eb97846f33110ade27097be855f074478e4265ad0e086a017c2b7005d093604c83d88413082415a82af139d082655a82b113ad07de27681f7009a13b4cba803f03ef5ddc9fd41c7a21221320d2c4c50a2e1de2038c02700e104d60c283be816b08dc8f240af8562278202ecb6b03b6073c7874031acaa00c201cc5932c2625ca018c593332d00be4f082b51631000e017805d0072000c12f86a103ee4514b8f9179054a0a3c0b082dc8007017401780390d42000c7588eb5221e00c40e680af1e5e5b1c8a281d323d6166c1fe92a318c61034390813509a102be30686a100d658444fa85b9016900c6887803900ba00bc0018421015e3cbc0e39179049a3eac0188229084a1e643e69215034a16348f191eb04121014951424dad8e45144df82651f59071e01c971f005d02be017806b063e451405791790522071c7f740af8072017401780031d623ad40cc824d2cca086494492731fde3eac00e8097015e166c2dc907f088d0c7e035802f007201742e298590d42000c222937708ce3eac7f78ceb015d0a866b68fee810745e402cc29523b900e6041802f00ba00e479796c7228a07ec35380591fde35b407cc24705b5016635384612782647c16f8377321100e602c9145005e017404180391fde0a448bc82472d2900e6017805d0d4e000c8f7803923d6042c7d58027010610847588eb52782647c536917905421e6493d84cd051e478c8ee8433087605dc3ba851e80b3000c017805d23de00e48f5810b1f56020c0f2969f25023fbc8bc808b01c603e402c4083807247ac02e802f221e020cb0881d30d25020e001802f00ba47bc01c91eb02163eac0188243084266cc3e8879b084a02cc8bc80830d05042e085910f04ba01140fb9145034e45e414895411fdd07de0f286a705b5042e0d39179045603d479796c7228a069c8bc82911fde016c230963881eb10844a987d11012133421f91e2807347bc02e802f021645140e48fab01ea00e41da802f00ba07342d0831f22f216e4352970d07c6000c210802705421e6493d895100b34a348f1403981ea0734017805d021645140e486a5007209dc16d40398216451407a910f03a23cbc001802f00ba07247d5803123de090c0e685b90d4a108492e891b1fde119c02c80850bfa02cc2cf87990072478a07ac02f00ba042c8a281c91f5616e435291ef01ea443c2d081fd2e1a0c7c8bc81f7076b0fec79741f78006108401381f70f320a8218fc2470c323e42150c089046202ca0fbc3e324f625441ff91e281eb000c017805d021645140e48fab0b721a948f78421048600c4cd987d10f3610940599179010a49742308fee807300e407a41c9834e45e44df81a722f2071e85d9737037b0a3c8ee41a78c32214a085c05d0b7200bc3528eb11d6a07c473d81c700ce01942fd977d0e12664c990405d805e47c402e810b228a0a7c7f7966533d1042e017805d0216068612f81e50d5a0b6a085c05d005e000c887810b03423fbcb3281a6834322a4887810b00ba000c0d081a7a2f208a42228faa83430174432802e815f47ac00184211e5e584407180af087a65da085d10f00ba000c210810b23d616340d09179034e45140e984451f561094afa9548834f01740d38f2f23e200bc0f782991fde0a5c52d8e68834f000c21089530fa21e6c4048425099a06f20d0d10f0216068402e91f1005e59947f781a7248106f68f184491f55069e88791eb0b1a000c2108eb11d6a08649448fab0022020c01880b30f321f3490a81cd2c22) (q (ReplayFast.packedGroup 6 0x53d2223c8a31fdd110e8a294511fde10ee01b971f1ad90f361e683a6881b1c24c3e43b784a66442195d6e1002e16fc96c859b0bfa13b40cb860d30c65aa49c190448647111424242af8b8a4a7473d4295805a0eda0f5c48d0e7607ac3bd42919b8200145a24229b586054a0f5c54f0eea0fda0e4c19906fa04aa081c10305d1069e9b586bf244900ae2c6802b0fc104a60949986831b002c174414d9e9e3e942498fa8821718d496740fba20a45bc1148fa280e768c47af405d855e017489740598c9624c201bc073006e079c01b8059344200dc039805923e203ec7f792910ae2656207dd28101eb0a348d3407380e60ccc07a4073a21e47bc03991a7046e0164001800518e209e4048868300e6000c002910f23de469c11b8c7104f200dc8f8828b051a47747f780fb217503d603991a700b200dcd1091f105160a348ee83cd1fdd01ce8878059006e01cc07a85c502160b4416b81c725c9042e8f7805901ea069c7d5803703de3cbc0f891eb039a042cb18843b1fdd03d601b81f123d6073402c91ef23e21814344814d081a0b4407a414d806e07c48f591ef23e21a2430281cd00b2000c002810b1b7205347d582432cae562421083e314810536125814c82170734001800505a605340728c7080e700dc02c9a210e9201ca07ac14d01cb090c7d54073a3e200dc02c910f000600148f7807301ca1a2433091eb188639f47168011325503968f791f10c0a000c00280c918e2092c7d58a03014e595a064c21d05b101ce01b91f11d6a3ac407296112db60634b6c4059a3de3ad4758803703921a1c02c8073234e1a3c8f581eb064501ce02c81c90d0e00dc3a481e505bd01660e4868722f247bc01b910f045601648d382710d1e47ac0fa8003000a31c460181db1e5e5b0419597a480b3443c0e4868723de00dc02c81cd03e207bc8f58f2f0d1247c403982d102163eac21d8fef08c256a2039d10f006e01640f78f2f22f247bc11581f123d6254c3e8879303921a248f885c5005607343438003000a3ac4638827701ea58042608fef14c2032414a91dd00e642ea0e4c0370522079c01b91ef22f218240e48291221e08ac206866708b60c9ca928fee881b073400181ef05a20b5c7978a1d007210849ad4291852245e401b8b57234d0c8e2d082a180ae38b2148c74903910946611829735ed07268bc8003000a00dc0e4825103ca697c638845b04ea3fbcb00866684a307248f791790006001401b910f045631c413b827103e207bc16991eb1e5e36e407a84c0839345e401b8059234e0724b4f87e68393016451791a680b345e401b81c92d3e3fbc9298058839345e48f890bb052e0a643b491dc81f701840ba97a280df05d4a94406581f63bca02bc5bf1cfa019c0324007800e68ea01bd145006e469c037805682c3087410b4057806e015c8d34037839245148f78037054a10348f581e922f2094434491f12c623fbc14d816084a30734168814d1f560b5c1528251221e0a4453691f1053a0582148cfef053e5a548f842518006090ccd98a77143a1f4c1f180a70f1642ec4b1848335ee47c423089ae829b161c97480c1080647c42108047007605320f4c1e92289042e08580c083d30a9414781608393000c002914523de07248d381e91f5608f4638806f04e907a6d8984430392469c8a28037041a111c1288322839300dc10280371e5e07e40e48fab088647ac001800523de00dc0e6910f048666cc63887d305a609dc3c5843b1fde58c48f8868912c6029c02941c9888647ac001800523de00dc0e481fb0076100c8879179045631c44e0810b33d107268a281e904ba0114aa081c883d347ac8a2910f03d21a248f881a7021657fc15041e983d20a448bc824b05b90a46797822b05221c4407a8fef2cce65da0f4c587039a0b4c0608421021607a48f8445b920a469a221c003000a10348d391ef08863eac11e803718e2080413c4443881a45142cf8442888f03148d34443a3de45148d382851fde000c002910f046e31c41389631010d11068ee9a77217510eecd987d10f261e6c121802b010907260e48fee881b081c01b41c98392228a1ffc09104a256ba1fbc51f012e1a0a167c779082e4eba042c08501c6656c05883e30842121210ac735112506f62068a1081f73d7c0718fcc80e758d40c5817100e60f8c241848508b6117422186f680a727840028a62806f06f48f79145234e00dc8f581d700a603ec01f821518060b3c7d58275050a3fbcd3f840923e20f8c50a8828859f469c8f581d71806110407d4215837a451401b91eb00a6469c8f780fb007e0874d2f823d0366562c7d540fba34e075c8f7910f046e300c138806f850a0a1c3c38fee80a7469c0eb85b500a603ec601828723e201bc0eb83f681f7469c8f7821d34be08f47d5958b2dd9014e8f791a70d1e166201bc1bd228a00dc79797b3006e3cbc8f791a7087603ec60182790816063c10a91e30842014a01bc037234e03ec8f782cf050e47c421283e307fe478c2238fab01d201c4a6d8950888f10ec07d83f78882300a167d1ef234e10ec07d8c0304e20a1c8f885b91236175a043c28723e101be1fb8274806f469c8f7844723d61ac40eb806f059e00dc7d5823d1806021c13a4037806e21ca167d1a703ae47bc88782371806021c138406f8d0e111c8f585b5234e075c2cc8f2f00aa) (ReplayFast.packedGroup 6 0x212c20982b5019e4dec41094b115f9172e26f83d3325255aa2e3c21d102a5af41ac45a5a12613ee840827b2149031614b8ba6806f031419b803689cb001465b8f5b16f9031627d80c489af139452744af800a12ba062cb0d15f600dc1aa833d28360cc454e80c515e1020e26b806d0105167e380837c8a8f151c76d403789f600da29cc0051a7d118692c8c76806f00dc4f184612d7a11849918461006e03644f3853913c9118601b84608b331d548df455da8360d52276d6af1ed9118604289d6806f00dc2768553067a000458480372d7a1b9c06c9a6508c114e619e94488a57029c26c847908e214ac7ad995719bd14ae4c0874329422f8a230c46109f7154c27cc33d0001118601b818901b25af43739628806f154c19e803708c2000458d4461806e094222ac0a70f62205c0ab97e9341d00de01b845488b7356c65a9223177111562a9833d00022bea221c1492421021e3e79994806f0014586803724b214dc00284eb067a0d54221845506d2116c2388087059a0e3cc0b8afc88b70da4002838d31fe2c0201bc1c7000a00dc58184eb288a001419e84550b322b7a01bc297067a118422d8037000a13e4585445b867a0014850835d09f6116c59e44fb800a6794585444388f211b4a0d808704060da4d20844289f314ac00286c72e522a72230c00508c22cba257c2971a7d1186a248d5a852f0a5c2578539277e68d419897930b3d0a5e2308005052e68d46a444af867a11842a9800088c368d457d89d508d22c0423084af052e0cf427c82cd16121bf4a8487f3360e167a27cc477160d1186257846908ee68d423984f9161e2c4c2ae8b1d08c20f4c22b882b0f8e0dc4c3444f9b46a11dc23484af067a275427c808708860b34a42937a895f14e49df8a9c852f68d41e684af052e00142349a3508e63504d798862895f68d423b811b052d11061e984df0a92047c37984fb248d0a5e2209a3513ae11cc5878477163211a414b44418e1e14e423b9a3508e6108419e859f0e7e11041f68c5d160e0d4c32793f70d8212bc57e85cf240e169401791ba8b4b092412d8261230e448cd788fb6888314e42348477277e68d4239833d088213e4221838d31fe02122cfda3506a911061db8aa9059a11022ccc369305223ba2c6c6611ddd0a2eb6a828a8ab3001467d44ed87424962260c00515f9118645c8b18806f00dc1f5445ba92a679445888c3149d115600281851539110e0028b0088832ab45528499154110ee00283eb149e2bd45aa8b1e868f001429a83468853263c00288e687d72ef40028aa6879b021452343b793e200144e6432b976e00145504327ad5e3d9a191c14917450b7683a90ad060641a215dc7c52b710abe778909d03be419a150d0991ec203a477a428b9a9a4cac1454297b5e62c4a145cc4d172509460028b088407001454e41e9800a0b2416689ce838f001458641a390324c9421441a1800a225a07ac00515bd031608f891c815b001457f4087800a2c1a042c00513a9020e29592de80df25ec6694037806e293a02bc00515e100de9af87f32759000e037800300560b7a001c08523d601bc01b8f2f0106015c7f7966522f200ac0018005015a3eac05280a718e242ec12f9737221e47744a987d1101213348f1843d2c320a5c8f84085840e01ba02bc057006d020e0378037010659948bc808526ee47c414b8202810b45140378037010659948bc802b000600145308529010a0a4c8f8408594c6031c15286210cba1184aff82dd14be193c22a8a66810701bc04181ed2289020e7f7843b00df00ac7978037234e01bc04180e901ce0aec7d58fef04b25acc517408380de469c0158f2f000600140418085228a5a7c8f8808723d607843468c3e810f020c0378085238a4512042c02b00de3cbc8d381d500060014501408380de469c0158f2f000600147f79451010647ac0f08c3f0d1a47c4d108904810701bc01b859b28a23ac475a82a080df01bc01b808326ee47c48d3802b05161102041c06f234e00dc8a28083041a0edc0624083a28a00dc0378087234d01be8d38fef1476514403791eb234e3cbc7f781cd006e116cbaf8219038e3eac10e8253004e443c49b87d10f361e4c042406f87d607d48a2402b806e00ac356802b054a07a401b806f2e3e45e4041969f259206848f8961104a20b6a041c03700565c7c8bc8fef146a01bc0f480370c1a6884157808280df07a40f6802a80af038c0568faa805703d40f4802b1fde0f34b4f91f1234e015c0378a1e80af1ef48d3402b8056015c8d340f5834647c422180f4834703d419381e881eb00ac8d38fef00af28ec34f80368057469c0f48f2f000600dc02b91eb03c200ac07a969f23e21a346288529141203a47d58559088a24a4060832333de2114a839973221e08741f191e3249a315c0d1940d2af100ae01b81e901ea469c797805723d600ac0748fab088a67bc19184ef2a0d00ae8d38037064e47c434681e100060014140917932220edc10e802b221d0c9e193952481eb469c7f78a3b234e3fbc0f480370c1a1714144827f0cfa0cac8ee405783d2015c8f880f50887469c01b92670f7903d68f880f51fdd015e75a8eb1006e07d402b432ba2f20dd446340578b36015c19540ad888a02b20f4c443098200dcb3281e922f113062219145234e00dc13d926722f1021e043860d08c2)))) (q (q (ReplayFast.packedGroup 6 0x32acb489a988e5f060c091849506ee5ee40a781470a1a4de4cc585291b1625fc4c19aeb108a1ecc656834d2816056c06c810909ce5d7439781448e0b257c3fa46ab8c8a1d747899b110d271aac0bc44958652060c19986930e7613741858845108e493441e8705281a036424a944d2b1a343224ac53f09ce1b042509365022a1bdc24a47058666060c6478a2319621c14604473b86660cdc0c18a551a123634617870586da0ac4860839921491a4e19983290306048c349830b108a49343a1940d01b2139c3a4870509ba1cec9e7985318611d0e3a18cb08d270ca419b86930666060c0918d8b1b1a32b41a6940b01b2139c6178d090e0a0db4a1b839f10491d2668698711b1d1d0e6579acb29651cee68593e1191d1cbe0bf8df932111a4e3498a568e3b1c740878c8e8e43295452c931b14ad1c766848d0b26363432388c349195501a609180688e0b1544734992f2f391bdebd4928d00925a02034c17900d2495a365c10f2162220a361c3bb081d1afe25f870325951aae40e861d32b262bcb13469da1c65734ae4469394b21cb451193df14a91a361a49a608d0b12249ed466789ba0c2c36093008caf1be41b687708c83001461344ffa50e13fa31ac6412c2918ce0dd836d229910ce158913485771a1c15d41ef83de10ca1fec1d307f908a604782288c5f00dc8f545fb804e26c22efc5871511165617d8594878b1b841e245d7806e4e822e5c4491479171e01b99408abf177c986455d8a6e6282090c48f024114ae0ec912a89cb00dc8ee44d7b3aa2b62258c36d0fb512be0678d66894f109c402449d9b1a3434b488c3285471f74151445b899e67143bd43c5878a129222ac005088339845814213842643221f5c65d10710da639a85fa85a30da416843c991e600144cb43a3955a00145e34397acfe6ab4d5e83a2868308741958855355a6afcb3f432b9f2a4b1cd5c4213843a084a168c7f3096249ac99d84f709ea5c5215bcdc7000a2d2a109c2130051046e08d8b06852f2c246849457176105a681f91b5092646f20aec005006e2c120a5c525015258da037c029219100de0a580370bae01ba062c6f3299901be01b814b052e152c037853b0e6a0d441d083970682157c25384bb2d3668a2037c037029603141688297067a4c8c06f806f02d229546c294ed1762029ca769007019a05720b4c06f02964c8c373818901b20d640b489cb219905a60a584d9006e53b406282d1067a029c15b8169175e3f2c65542b797660524b448cae82d31b1c3118fc104da483a037c2971ac200dc0a5818905a24c8c06c94ed052e0cf4373806f17b2488c66a406f80de43320a5c2d1018a001419e84af02d2351c1e68149029505a616880050aba2e8a0abccbd2a0232fa0a5c0a7093a03363db87a52c1503161688037052e0cf423885c7019a53b41a081692646036423c80c50296055c15b8a550292029c7ad88951b950ade5188f5b19b9055e0a48cd31bda5d3c6e4414b81ba1b9c4fc898102ae1e140a583c91fe50316066818908f20b4499180d9006e05a41f694270b8e0d04a768471052e0cf40628149056e4f4406e86e701b218bc3638fd1145628842e58a26856f052426c93d1029233346498a29198a047c379955c818b033401b94ed13de0334168932301b20a5c01b847129da11e426c85c7068221ac06282b7021e05a419e80a702be14aa15bc9eb17064fe4b0340c5818a03320abcb8b021e055a0b4c0cd0bae00da0abc0dd0dce27e44c0814b1f850336168803707da171c2388005052e152c19e8c7109d61574066815702d20fac244853708f21e9c19584d70dfa500419c97af0cda1a9c15b824d04e505a62728471000a110426b878306ba1c640a4942525e205a2220c471000a2f0c5dd83b728020ce432e8b53056264ea0abc0cd006e11c407582d1000a0a5c2148634819b157401b82d1000a11c414b833d02ae03341f5832b0c663502195c47908e200145dd83b7065611544108719134d03361f68471000a365c52e8bb9019a052423c8d912aea11043848d0e82af15741688297067a124422d84e5021e503441b87bb24460dcc0ab445b800a116a31acd9d33460d52319c0051eb6291a317c0d90a5628ca315c0d108811396238800509ca289226bc005111229921f5c3eb000a135a062c03729da0312257c4af05a101be6ad86c700dd17eeb6994688bbb3f147f382f71fb1172e379811f10590b4601b82d10b962c242ebc3950f05172e01b82d106aa506c584843bae7a1e0a168c5c708760d0416889d486831cfc1a8838285a300dc1f6843b284e0a5c19e835915fe172c1688b071616188c45a834085a32bfc3878af715ba341c364973f0c462ac416882b9237e592c8e145cb887600dca76829715fe11c42eb86f3153a2c043dc811f06d611e42e58afc8baf0fb4a138af08877275457d833d052e00dc1aa85d715fe15742ee8adf160e0b341c987f7107a17ec580846d15fa173cc65871511da10ea2fdc2cd07261fcc9358a9d019a624457845dd87da4f2cbee802f06ba19749e083890fe61fe443d95f3160211b422e85dd09d65c240658e468bbb1c3c55487b50d31175e2eb8afa8bb31c24aba45d795fe175c23885d916026a8c06e837b28d21a9c15a96408bb30fb49e597dd06ba19745808413056a033ca9f45d788f211c457d8b0128be) (q (ReplayFast.packedGroup 6 0x362c09b83ed01e20c34185884324d6509c25e4297821614f409b83ed066e03c41868297284e0dd41a684b306161b249ef987110862114a4798db1a02042435f952e88cf047c06594a486eb052465684fd34f10a5e09b833701e20c340858297069a0ca4273837506161b24c388845108e523c683883d10220424975880719f90dd619b80f109660c3214bc3ed0a5232ac6569aeb109221ec14b98f7191d0a5e384837532021e04652865d05725f1c2338ca0826f0cdc078830d026e362cc6e8d8e826f0cdc078830d052e04dc3038d8d06164f7c42198db08d635c214bc337014604dc342829727c21d22342c337026e181c6c68d8906161b24423883d2fee63a2303ce6f01e104de09b80f181462ecc5bd8337176261c407844bdab22342a259c52931ee3422186c4bd09ba12cc0a498d5108649ac30383290619181e25e84dd31aa211c41e8a2330d60ca451b4137826e32c225ec33714a904de7378cae8217036425e8337026e042c0a484d50a52155c422924d1086181ca069ac71961181e0a484d50a52155c4219ac71b1917360098b3685eb0bd43f745558de63d9214bc2971b1913f69359a9a897b036419b8a55249e288a259c0a313dd042e06c833702160524194834705c60d74acd8c8f249e34221a3c32901b20cdc085921d108649ac0a48347097a6a6a1a3c6cb195d0c369ce8d0a826f0cdc06c810b81462ec45bd80c501e30ca45c840a3868e01ac051813706ee14a4002896712d235246a68c9f07da03c46a0867529ca33ecc3886f31a96414c29f810b143503c61bb8137000a353464f80a31a9225a44b3834709ce01ac523830b108a20640788d3d08ea34fcd0783b107a6352c29f8edd061a127a1e9c34d0e8d03c60518377000a35240358347026e35341f68a470616210c410896912ce0f4c2598d4b1dba0d4c38380f089670ddc0028c9f014635249ef84fd2a41106e9fe941e81e3696c69f406b868a028c1bb80051a9213745239aeb108a211c41e83470912139c03580f11a7a0f54b848c9f19f661aca268d4b0d8212849f1936f02120ec4a7d8d3e81e30ddc00283451a8e291c15c80a31a926bac424887b108e20f4be3865d107233ec379939680d70d1c1bb80051a8e028c6a48a471a826bcc69e84e706ee0014d75884910f6213c3d4884310420ae433180cf01e2155422b869900d634fc1e885cd0d850f76d798d3c868f14a40518377000a1d2c6a44345826e0d120f1c1bb03c5028e278813706ee00144b389691a9a1bf40518d43114e0d1c08699b90e510d1e1bb80051a8e04dc6a680a31a860fb464f87431a960d34d75834710862114410916112ce25a42a886fd02460ee41e1841b0d0a0f74a1d40a386ee04dc0028d4d0dfa259c3a184f10a52135425987352a3a327c2af865d021e028c6a382b91a7e15042ab888327762122259c377000a352ca058c9e883734f46a38c451a810c36084833d248904de1bb80050836350c3b381370c0e352429487432ce2211437884b3061a34fc05398c30ee1106e1bb80050c0e35242949671108a493439d430d88ce0ddc00286071a9214a43a19671109221ec423883d108a13744b38767026e25a409185510ed212242738c9f0d1a351c397846b1a7e029c3b886c10dc21b64a268cfb122655142c2841b315e051cadb9ad306191dc627384a127c604241d894d28d1b1a3469e476986ee00143038d490a521d2eb388845249a350c39dd40d193d1cbe1bb80050c0e14a43a5468d8b9e4e22303c377000a1d9c09b87430c0e350c87086dd28520ec4084868d1a7a4dbca9d8d3e8d1b0ddc0028767026e181c6a19429021243841d88c9f0e8614a49c788450f6653ec3468d3f18e2193c39746078ed20ddc002921d10864cec303846f1a8e49d439d46078e860ddc0028d3d243a212443d884f0f5221143d987690ece04dc2a98c9f021e1a34a4e952718e20ec469f846b0c0e351c04e938905725d823b4c74306ee001429484b389663502151c2a324e904de1bb8137000a352c6a48377000a4f8464f474b9a9234f4d0e8d40826f0ddc00281371a991d1e2949592826f1d0c09b83770a5200146a584b31a820cc467d945b09b611bc69e434586ee0d12259c0cf096504de278874306ee154c00285291a9a0d546a58d47193e1cb4a059aeb069a350c42283472176000c992853d026e53043a3474386ee0f3239dc33119f51c1e2738c850c8a64dc36c8671259e1c1ca34853f2f8a1224091855108ea529c16782490c3a0954358907f089a6b140b8849b2a9d1cbe29f94290dba0cc43ad851d0272691a2afc4f111921bf4ca5855f0e5112c625887dd0cad1bde976955f02fd03c615c80cf01e11b96bce9b0c892b1b9413c4377892a1cbcbdc851d06ee1df433a96030dde060cb028329024605fc7938151029e1434cc5873b01b60ccc02d81450dee1d0cc13989318611d0e24a97b90a1a1cbc194814f03065814199812306ee05fc0a8851d0efa19d406d805b028a1bdc793989318111ceebdc851d06ee1df40c1812302fe58c479393793316362c68490e7066632b4617834d28451cbe24a998b065214a4397873b249e03643a1895930e226123a1c18302465ee4286975d26f2662c88f84e706ee05fc0a8814f0a321544011833300c6134437798272d1e361c2e88c308e771cbc1948529191e) (ReplayFast.packedGroup 6 0x41ca365c2211e96124c7c346c3847208b4817849322bd1aae12291be8d533d747af82331ead0a9e15390ef21be0a3c867469386962b7a31aca190c6a3dc2346c94f25ba36d2323d8bf1b6901ced1896b100e518d604894ce8c6741dc86482431ed9183e894920f04863f02303c53d0421151eccf98a289ff032c0678aa489fb14fcbe044b38a2e14442dd936a893b2bbc0518cee88874dacb24443389ce4a34b2d9777042110c64e980a3147d102e4f180a3150d0ddea68959086a30db43864309aff20bd62a380e701d23d1a16aced31d7e124c72942af822a041a151d26b2b222bc214dce8f1d1a4c82132c6612712505ca6c41e186da198415141d58c7248949c1990e831b15a40d6863482b306345b640af81e23602035c33300d65af40ac806b0aa602bc61881d518620f4c60441d5815e056403594ed16a205240ea93231812554406c406b815e01ac19981e083470ca4603406b815e068c0ac8733066601ac1a882d504ca02bc1a8810b0a7e5f14322875d16e61b041838c2f0e0e0c220acc0af02b1068e05781a280d70ccc057806b03c30ca460e406b815e056403581d5866e30ba035c0af185a01ac26e939f16a1068e0ac80f10e6505661998ab2815f0cdc0d196bd015e0b540ea815905ea2c220acc0af074a0b541cc81d502b20ca40e6829b014621b468286331b05056605782d503aa2c345828b070de20782057c1a32d7a0abc05781d505ea36346568a551afe0ddc5d883291a12056408f836f1ac2418423a891685eb0ca46c68d091afe01ac294990317610abe05781d503460d440e696bd055e191462c875d1e266c4417a818302461a4a17ac1a303aa02bcb5e82af03460d44322875d0d825af419481d506121c1c5d68d0505ea5bfcacc43099b06343426e86ff28990abe194829b014613f40e68d0503760aba14dc1cd05361bc41848bad03c22eba184c2f50ba21b2c6be42f586121bc438a871b09ba000468282f519510c26442888f29864d9cd60429b9b12360c294849c83c313742e8943f05c902be0ea81a306525af40578183161a2c245828af12b862a72057c1a3065207541a881cd074e57541c281230d560734057874283ab068c17183991f923a040e6946f20f26b9439a854f06a20a6c0ea810b091214fc273915b0f4e6554d31976d190a10c402c860f2af611ec02798f883ab2944a1b8d04834707840d181d507320b541d28309066e496420580d90a5e32bc6c58d8f1b0e1b3408786f12cf5102e06c81cd29da1e0c1f694f30dce5f3c6578d0b1b162ecc36684b2861307340f081a303aa102c1cc82d5074a496419b80d90652154c21990a1346a13fcaf193b10612110c38e440b874a496406c8399006e53b43c183ed29e61b9cbe7877d2782102c1a686cf2171075619b81d488872ec46b0834d088513fe6c68cb1176a13647e5443387a6288a0eac32903aa068c0f080370a9607340c484eb330a4c8c1d3850701b20d74bce871d037610cc511810f0e410756a7981d484cb006c0068195033210c405e864704e107560f094ed034600dc0c49a3526460e9c06c835d03aa295c6578bb31a1653fc6b141d5839a07842a584eb330a141cbce803703120e9c1ae93230dce0364d1a94ed03460754238847901ba0994205cb7b195a1f5451186c701963f7a132c1cd0d865584354973304ca55b20eac1d506132dec51189ad195507560e6834d0d9e1b0c8a191a50c02102c0ea8f2c83470cdc0d1429b93aa50dc57841a383c20c24152839905aa0e94584829b24b2036426c854b039a0ca42759a35330a428437385072f3a181c0d195e30d9a480214dcb0929da496406c81cd06520fb437397cf0efa068c9e086cd1ff6480414d915686130784194872f0a9607342758e990dca2bc20f0c68d07320e7c39d8b05039a078427f802b23ba53cc35d96d9238e45141848d048e770cdc19480f116122c2c578987115bd1a36194868d0e760e6c3a490a4855f0abc89a473b8d1a1d2c68281cd03761da43a4873a8ed30db46c1474b839a420c68281bb226a1d261588a508e7744c44308e7b1cd245748d782991fc51a6634c8af08d1b1cec3464743855e44d40dd8af08e7703c4397963c8d1b1a34078872f85622752346c0f10d1a2bc48d9869986da2c32346c0f1039a46cc1f686bb2f9e4664d26913489ff078400042af90c239ec734916523820a647f240af856602ba0f0cd81069a32a20edc2af03b63bac0f0907087b7012c27f41a395ba068c54c40f38d321a34cbf80f287af0f5c1ed847e8e0f1374ac686ffaf02223a365d5c31a0d181e3038b4715f25e9a361c34d0d9e558475691a523d204ecbce81d703c23c5a0e2c1c51c5a5e742b386ff326a1ca235fd1b31e7203a47d846998d1a3c240e78f188d1b3c8ccbf90f68d0b10f4d5d460796622d1c3118b4a89fb0ac41598a84897b07140e1857300260bb2259c36b13d1119e378872d0d8e2264ad943d3869a00020edc2af03ba076c77b4375aafa41da186d75321ad0a5e1a7984c834706ec1b5914c81e303c419b8d8b09ba028c5d98329273e342a078c0f1066e028c5d880a316f64f84c388bb529e62e42078c10b09ce052419b80f10652068cc208297108613f4c3883d3146d0a5e651987119fd068e684846714a904de3a286c11032042425183b13172068a078c337052e))) (q (ReplayFast.packedGroup 6 0x139cb849a570e12049c040945f06d20a6c23c877b11e20c44c6040818e6a51bc29f87090ac223d401b876122b64b3c22e9225245e5fb200ac32d28de695c3848127055e005400d8081311a23d41bc93190536233c07088eb052269a2157d46f34ae0abc1888379160e63041b442afb16e2c1a148c33127ea073429f84330e6a51bc0129a570e12153c09384e7091204e409f84a1093e4bac36086d925ae43e442082a505220abc1ae988d0f020c9426b8584852351bc47c829128be51841b442af89ba498c1c884b70ff6150c9b385570a4a517c551429b8e6a638c20d42598a7e1b8498783c10b5d09461288d488383265405188e081372adc55d8ac309322b1a040c927000a234a012c329004a1224273812728d6244c2a785510702037470d8e431c621c62027d2772091009602784e70ae6009429f832d0652020404d97a105de522c2e6946d031611dc16f4117991a39acb98869b0d12045a04dc1270912139c04089130ae60bbc188838a81030ca4196804f09ce122409389130e1615dc2ba80250102108c19285510a1e144c0e080dd055e0b64011825904c2092404d4259865a013c19481270e16020416c82df0c8a122427389130e36108a040c329065a013c16c8329065a013c093870b0aee15d42b8856704b20984131824905be0a6c1c084e70912049c489832d0a7e10cc1948319006e154438584d10b8600941ef8081009e0b7c343847d08420b842a884e70a7e122409c81710942127c3a7983a85c341dc84990cb312643247b6860b2cad0a6ec7195ee84b30ca4196804f0e1615dc2ba8025024e139c29f848905be5f1462c84d107be0964a1d838084b30094093848909ce1c2c027831906520cb416f8c5909a20f7c04085c30b76191429f97c50866244c2bb8575055e0e04a0d87610eba11f495085971d1665e424e8c09191a0964051866915cd0966b1f849c837f00140518d44822f454c89181d11e7904461a4833f15f5021e5a980051529013e2738489024e244c38585670a7e021ca3585bb09a2170c02784a1042204e493f990d1369013e093848909ce1c2c04384d10b864b9c2dd853f065a10cc194804f0eaa1ac408890f7238244d48dd91bf03a61a242b14111824e1224273870b010e13442e1804f065216ec3aa86b125ce14fc19684330222158ccb692070d164822088c841027e629a043c53f065a10cc02785b1060e021c3aa8111022e16e474d8e7f050e3b4208bcecf1d3639e473f8ec90b0e08dc4d48e21027e399a088c5c50b7e1ac474d81111cf1021e25081391ccd013e043962b0e16049c273848906520cb402792e70b7e0c6470d8e7305363a9c75b81dd1805013e1968331010e58ac273853f009e045c0df82591c2e39d409d8405093d096629f80872c560cb40278e29022d06feb1596fd0a7e385c73a87770c861802027c32d010e58ac3858025024e139c244946b0b7613441ef804f037e253c6018081108106fe027808706620cb424484e7024e51ac2dd870b09a2170cb15853f2b9a1ac46da8c051806448c8dd81cf22a5013e0128087065a1224273812728d616ec38584d107be06fc2bb85750a7e1d3402785cb01264f6424f404f804a021c1948331065a1224273812728d616ec0df874d2c5614fc12c804f0eee3bb212cd62b0a7e122432192372bd6677cbed880d15ae222c56a41bfac56159c29f84a1042204ec93f884118061a3422488552fb5045e2888760810f021c2b896150a7e0262043c53f010e02661968432810f193c012812709ce14fc244809904b2045c1088087266d045e04c864f0c8a009409384e70a7e12243a68117012651ac909948a822f096474d8e872c6a0a0476841119da213240df8ec903ba312a04cc53f004a193c13780990e9a013c2a5864509ce1224093891309010266327812709ce14fc24484a104220f6c043d46b0a221d7a027c4e70912049c48980990e1615dc2ba946b09a2147ca4583df012e4f62012c087004a045c25086d9078a14fc007800d0886122427381270a7e528cb2d8025010e013c1e18009122611fc3228571043609da050c4dd0839021e012853f065a0ca4273965b29460f0c004873f010e0e0c05095f70d5a0d6c3b040a185c20282043c00d001e0f0c08b83c5094200941a994290a7e013c244812709ce0cb40889ac50652596ca519251001649c404343538db214fc39a87090ef219c4abd97ed0ec1021ecbc8ac9010e2abc5748aef15ca2bac571852533d5021e00280870692302c65a80ab08f5021e00296111f5602ac61b4025804a0ca41a94025822e12843aa874f078a50a429f804f024e139c196811124a2596c194975d004a002c9388037067a1224d62818b2582021c161cab301ef028c0004087843a124473580872246416c07b91d0810f087424484910dfe3ba47948f0905ee021c16146ff83be076487c90dc88f73b6c7be81df1f6d044608b84a10d8214fc19683292852139cb2d94a307860094005849108f61d5437f821d24e239e472a8ecf1d4a03de07b859305ee626408846ff8dfe1c3223dc11709421b04a14853f09ce596ca51804f078611ec75a8e791c7208fc386447b8a9a152c38d864508f51c6e288853f0ec11c362a7854b101a2b3c56b8adb15a61494383c6f120a51bfe73c96e91c711b963728241047e3d9a372cf57048a) (q (ReplayFast.packedGroup 6 0x2ee00781992b5902aeb3c81af008a09d203bc06b10a900860358e5c803b4b14bd086bd0ec5005e5838337065201ac0a38b0915be2bc426e833315661744a1c82bf033e22343eb81e2801f237c05f800f0a7e0c94d31815f0756005c26e832909ce084424f86c102120084c6a801d108e61d44b24021817e003c29f83ab04221b0400b852901460c94d31815f0e0e247a00ec325002e0ca40af84dd00d6051caa595a1014a22f200bc00f064a5af44bb400f870625a4007801700d6051c2bd856d0cb2317c00e89c311e6269431480ab1f79007605f83ab006e694c1a9400f80d6003c00e80bb01d5005e0af84dd001e008400e8017065201dc47e896101464e7c48c40778652057c26e806b01e2236c03b80eb11d259ac423883d30d6235a075c0bf01d615ec2b6821680ef02fc03b9a5d18bd085e29e835a817f0d9c17080050afe01dc2b682170dc615d412188fb017e17e4472920a817f02fc23680ea85c302fc0758471061a085c4ce806b017e15ec2b68653298e24ec170430d875a0ebc1b3806b028e0c34312857b0ada085c1a343af875a01dcd2a899a875b02fc075847107820eb42bf80770ada085c371857b132219441d743c1a98e02fa1d6c42106ce02fc07583c108da0eb21e0c56d042e15ec328857f00ee1b8c1d7c06b1272483a1d6c0771336264c4c6986113310d9e0758471017d057e03b8982817f057c05f83670706238c4c9924f12810e0e00288de86cf01dc47d80051335090e10b8077001e008400e801711fa23ec36388d882bf0f2405fc15f00d6051c12180bf06ce189447b436780d615ec2b68217017e0d1e32982e0861b085c03b89b7138d0b862bf80770ada085c3718943241d02fe03581470afe01dc2b682170dc603ac007857b0042007400b846b017e1964b7a82e105ae06cc4a1860e8487057c10b88fc82bf01ac0a38217068e270c1a78077137a231406c857f0ada1b8c00780210232252c0db940d021e20c4810815f113a090c3a2421780ee0ebc1e08005042e26f4085899a842f0f0400283af075a0e0c10b83c91216267c185884326be0d9a10bc3ad070601ac007857b003a02ec10b830c87830ebc1d68383001e008400e801711fe236446888f32e1e22ca1d7c383075e0eb418643af88e203aa1d6c3ad11be028c4bb43ad864a01ac0a380eb001e15ec010801d0ada005c0c384712dea11a432a806e864b0c9446f439786ba1dec3849aa28707237c1929a63021614ec4bb4325800a25a210bc21701d60ebc1d6832486d301ac1cb814686cf22cc00288c0867f090487b4325aea6119434f86a705c301ac0a3800f0ada06dc7b742918216000203bc33700ed09de035835880ef03ac2a6970b001e15fc0108583003a15b400b8291067e0b8400288b300ee23f41a1827733560f24c8a932d11ee23fc338940084ef0cfc1708291000a23f41a180eb0af615b401b846908e223a413b88f70ca2188c19c82df23410b8619f829105c203ac2a6970b0af615b446088e3133a0d34192803708d211c44c889990ca255ba192c8e30a6a0c9219fc33f12810c961e480a306490cfe00288d685230cfc98a80eb0a9a5c2ccd58367052200141924291867e4c541b383c90e7e03ac2a6970b001e008400e8017116601dc47188d132ca0d84ad188ff0dfa4c6414888f686cf0cfc98a8366867f0cfc0c2818306cf0f2405188de867f0cdc19f818a86b763cc235865286a715ec00e821703390cfe07583af0af60eb400e8575002e035c23284710cfa04cc4aa42759ef209d40a34307a1d643d417d901482430484d2f9165045e46fa170c33f01d61534b85800f003a02ec05e806b05c2529c23483c901460c1a19fc0eb0a9a5c2c0078021003a005cced80bb017a01ac23499ab064a001447988b300ee63dc46843259182265c48598f712b90c1e0078021003a005ccd588ff11ee22bc03b42e181d611ac186427791c622cc16688f6833b09dc0ce814685b30b641b28e1885b32ed41b38ba285a31cd454b42af85a2644a14dd97d20ed0a4626a85233332155a0a3cacb000a31c419b82af15960a6c0a3800518fe0a443738c6121990a6e14d8c78855f0a6c39f8ad085372b2c0518b6715960014638832918d62b2cb178c7c8523062463841478da200145654121b4be088411d918a81c366740709125045e43a2070c2270482462a00ad46f002a162446e40d18c822aca040cd99000a2ca200ada57004a020439a946f0a7e122427397090e12153c96092cf01c2185433b8015024212b200ac7350a7e1c249679a570912139cb84802528de020464280e10c1a1d6c360854f0c2a051c33b829b067a1dec1ae92c106620a4400a80d1055e0b64555987f065a2a5216cc7b930850abe58b8b1b153e2c4c26e950e81a31cd429f8709259e695c24484e72e120094a378081190a0384306875b0d82153c30a8147053619dc19e877b06ba4b041988291002a0cb4157800505b236ec61e8da52fee0344aab888485b314fc2738a0102120fd424f42af800a2efc5e18b530a521374c6240e18cfe0f54070429b8a7e1d848ad958485231cd429f80370ec2456c6429585259d0056d2b8025002903862738c850fda161200ac081002a0014a378d4681031cd4a37945f06d23b743368900802b51bcd2b8081002a23844818b1881031cd4a3780250912) (ReplayFast.packedGroup 6 0x51a291c523028d125624a81468c9b1a140a3406b80d6051a325c21d35e9191e10e869c834f069c0a34007843a001a322c21d359118ee10e96e68c730874b7643d9843a0f6210ac215028d18d610e96a68187087406146299222051a287c50f028d184610e861080b301640a345818b02051a312db11028d18569fb81468c1f08748b9460b843a694a2fcc21d3569179610e971a8baf087472e45cb843a626a2dfc21d2bc916c610e95028b5f0874aa0459f843a66fa2ccc21d2d75165e10e8a808b130874ac74585843a64fa2c1c5d7028d15febe281468afb0874bbc457b843a215220dc41b028d15de62c81468aeb0874b78456d843a59e22b0c21d2e41152e10e95e68a87087493c43ad875a051a296c63b028d149631c814684d309a40a3425f84be051a0d5c1ab028d06de10e81b684c7098c0a3425b84b6051a136c26d028d099e133814684ab09540a3425d84ba051a130c261028d02e605c814684af095c0a3425384a6051a127c24f028d091e12381468497092c0a342498492051a280c21d245902de05b8146836308740d841b3843a06ca0d7c21d035d0b6e10e82da85a70b4c0a3427984f2051a139c273028d138e3258146835b06b40a3426f84de051a1ded879028d07563278146809714dc270803728521b74870915b094a078c3ae804b0e7210f4abb81d50779110e2218146894b00dc77d86e11e0d114e59c80051b6103065838d7d01825af46c340c180d6051c6be834f14a6029403580371f5668d4060444b844a088c10f91d91f46575c882431d80d6051c2518234854f028c6be428f929a3ddc10c896c84e308bc8ae423581b205a62928169047208ec7d98fbb09263d4a107c06b313649e4b5d84a5011e051c1078009008a1d7494480d9033e0e94114cc0f0a0208b48459001092642420cfcf89033e46740a682232062124c8b8420f80d606ba0b4c169048a3e4a0cfc6c30d963e4a047c3a1073e067c194839f011e0e840358147046a083c72c8e5720d208a450c9ab7295908a61d08e571cb201ac0a3921b042e08a4138898b1ffa41d43aa874f2f223dc211ac06b028e51f41749ac32959083e1cf83a100d6051c90d8235212a0be417b90a320061d54107423580d6051c90d839f011e0e8411a997d074201ac0a3820f0ea21d6413894ad1c4e389491b42718742083c3a8806b028e085c11497f50432396c225420f80d618d40a3419f80d6051cb3c96a72de2196a047c39f00d6067c10b898b07420084b53998b028e486c1948271072a5894174808f051e1d542718449041d0a3e84f90ff08a60bdc153427180d6001a107c20f01b1067e1cf806b028e486c18e92792cf206c40d7989b2d765bc4252856b00160364177819f02d20a3c13895c105f6088c8b1431d87420c74035814734e2286218ec3a106390a9e0e182a72e25023e02194cf2a82023cce94525a33a053411e904d23c2124c8f644b38c320eaa007c00f096513f600784fc8887003c22141d5801e0752291c00f2541034e00780d280d3003c03441a7801e069a0e4c00f03910b3e00782ce8a27003c9ba410d801e0432287c00f0c990166007805889af003c88644c9801e4e0a25bc00f28c512b600792a6893b003cb074481801e4e3223dc00f26b1119e0078edc88cb003ca4b4439801e6682219c00f32a5108e0079306883b003cc60441b801e5e7a202c00f1d050fd600795448257003c09543db801e17921eac00f2af50f26007936a878b003c98443c3801e4eba1e0c00f11350ebe007922e875b003c91243ab801e1612011c00f00450e0e296862508cd02d61c19107016a467a1c1c383046609048dc4383a23a08ec878435180d65692107c20f06a10c76035831c852301ac0a3834f05210da603595c9028d0d9e1a7869286b701ac323814686b32ee40028aa284ef09dc1aa43539d225164725420f80d6051c107832b09c603644dd821f2252446c249902286a3463c81a849323090d1e7428e99044638da192da9f21810c76a568146857f003cae886530afa18349ba40e581ca443c7be82452249039615f80e523dd0afe12082be861b41dc113909285c301ac1158146857f08fc7de422b8dca0c720cfc22b22c6067c2499188845708941188f92842f08ac035971b074201ac0a38029042d0a3e8ca8f9f044645aa10bc3a1042e4322138cf4d2065090e035814724360d62115c217045601ac0a3839f07423dc2115c021073e0da410bc06b10aa01ac0a3839f066659e4195821180d603020f1c03726c5067e8c18f8683371bf42cf416b8c8a051a0afd077215e0be4866400d801a001446e41538d5a0672006c00d12cd007e4e48986803709c46da8146801b00341cf815f00d6051c90d8199032a0cac6418f8b02d6006c87b916505f208ac2cc91c2803706640ca9699006e065400f801b30ca087c3a884391cee39e44ba88dd0a3e028c0a9416b833206540cd910322da087c8cc415f84ee00360358147127a00340af816b0332065cb1d416b86962612006c00d02bf0e64035814703320654871400d82be01ac0a38199032a03840358147032a003400d95c70d5a57da0afc93d00d6051c0af834911b9057e0cc897905c626242be85770cfa057c330917482bf25e44c4857d032e15dc33e866123b60a3c8a040eb8df20d4205fc7f30ff649ac9b399f302d5))))) (q (q (q (ReplayFast.packedGroup 6 0xaf4199856d04320fbc19982430fea02947b646bd98262d346038c1b2b86305a010c02107dd1aae8d386ab1f31029633983ef00d6288c052823f12d6418a2f2c5e50af608aa186c30d21751aa665480a315bd02ae055867c8ce70ca41f7437192462aba080c371020113de09095d721e50d9e1b38aec890315c42404101a6be210cb3884f709ea0402240c579090119be339866f0789199e23b87aa889761049a18a12832f065c33342218442112a0c6c2d3031907de2f081f68c9324d400d449f805a127a00bc0a3002d09663248258896718d403543f5801a0fd20ccc19909650b4629f82d08ce33dbc139416182c201aa20ec735001a1074b3786b90ce11916322816a839301ac0e441eb8e0607aa34dc6f502150f1e1e395132a5609e233ed0f304dd120624083c90ec109e64a78278856f0adc33e8b1c8d1b074c788458b8b16364a33ec00507a6330a33bc4df16b5199ecb786668cb3145c28a865934da3aa21abc6770d5208e41ab46778d52425c11f90668cdb028c55a4667811a0184011465b9636028c6dd46599d863b0428f42259f1a08947de45bf8b7e1d543cf45bf902a16fc00491010bf20e8432d4217842e2052259c5b9096519560ff9a44822304441f746539a2a028c579465194c2028c4eb46418b3a6b12287c33109e20ce403583550e460deca38828b0a1e1494271973104b61b4a292c1b91175143e198806b06aa0deca38828b027e04ec19c83e70662657412190a920da0bdc80444e38c82069a269c00502ba2a7213ec27d0cb10be688c82f923f512f6278872887fb04fc32943078276210217cd14d07fa3ec216ec2dd03a640f417b919285bb44b417b902480ff01fc0b584d2854f0decd51813c8503062c16e426981ee0822131c30704af095c81b82f92081095e17b9196827b19dc336407f84ae01fc09e826904c6090c01b806b05020fb4960995d0bce00bc00282a701460ae4530428184860cf407b802f09c6179a12bc13d04d201ac1aa82430eaa007a0bdd0e9206a0c0c8c7410fa8f21ae463a953102f501fe09e825704d2098c01b810f027e0e1c140807f0d361212140c5a506265b62087c13d04d2098c035810f039a03cc140831309790a06121801f2f621d54bdb90f90e4a139c373410f827a095c13482630486043c15486510a4a40d413e828104f609fc82b905f205a143c7e246518486098c134813d0552095c874827d050209ec13f97fb224e43742878fd88a4b090c1318269027a0aa412b82f722da09f4140827b04fe5fec8ea913b1fce143e18c9524821f01ac08784e38eaa0d52087c13d04ae09a4131824300d6138c0a085e70a1e0cc419c810f097a50a49b990e736020dfa287c26304d204f403582570a1e14922f3d0f720860c0c8e1452584860cec188831321ce179c32c450f865a0dec33344e3827a09a432a410f8486138c0d3810f000a30ea16ec2dd200a403209ec13d0212095c131833d00d60cb409c850f0a4a19440d3800516a62804849827d2149149619e94f90585143e09c813b04d2098cc0c41db83b6138e19e8651034e00145a9968b183d069e54a815d156904f609e81390262095c13181a72f6e650c8498e67214a6a2413d9080834f01ac0d3835484db090c2879950834f04f409d813104d209b4131800d04860cf403593650d7a1a340d3837d0cfa03dc42586bf13a9069e29284e300b20f0c26885c3034d1af612199d51d46143e73b82f91da50c6e19290928167153c188831b26825cac2874033806601ac440849310161e7405980050d3b30ac6d7469b83aa134a349d0e9224e0a4c86e454d8a9a607a346cea51cf20be476a4105820a0ba2154c2a920851a1614597fc8a8b007c09c815e803f007c881854523ad19f6145837f2402446417c91cc8cef19dc88b82fb21f519de18182f7239519b6823901b05f24152333d36532ba090c35d828b0cb3480488c830320ad19561218653a01e41da2a2c303209511662a284588ca300dc5ac815d1879176ecea8e571c920bdc72f43878536090a1b0d0db20220bec86842af81d23d420aec361000a2bc4157815d000a0e1c19e8355002a2c0c1b293468b6b0cf4c1f42af82ba001419e82ae86c30d84002833d0b6a0abe1578b0c8b6b0d8408f8005006e0cf448e8b4286c3001401b8b0506c2001419e95bb16110d861b0838706aa001401b833d114e2c149a38b028b1700145904137a64a188c09b424384860fba1f8c3f1196514ae1e1877a87df0fbc56f45018b0e16d40ec85da84e3140413891ad044245fa138c23b04e114068ec916f044a466a27ec5011a89059e0b38b0487bf164495b43b987be13241dc44d380d60d5224fc58b07d214aa1b7cfa11eaa0bec7e04345a086466417d91c2817f0d9406580bf26c1042e583811b00d61c44655811b01820d145d7836f0236030408583291a0e01ac24f84d31c26139c546881f0e8e1ecc6f5884525d63dcc6eb44d3829214a403594c328ae1ec4d058a8a893f046c06083291a0e05241b78529021601ac29f942909fa530cad095c30f62134c8e798573416127c1dd8a7489fb046c060810b28520ca46838e110cce12821b7c11b01820ca4683810909fa28041b78d8889fb046c0608345175d087610e95a4813f087404f42bf843a0afa055c21d0155051e27e81468c9f0874346418d831a) (q (ReplayFast.packedGroup 6 0x141c2d581e8806700cc0fc81128067085c019804d0b5a06f40f7873f0912544c210848d251a1baccee81ff328a11d421e84731d3208bc07a86cf1d9638d470e8ec501d21a3c02940f58a32141c1218cab00e6196434780f4845f293c22982cd0d39085e019804d32bd044e019854300d61224089951283df122401987e503de1234a89928d0b5a145c19c86e90c2907be01984892a26085c3f2826700fe1004d35847504b607ba10bc217044300cc24495130b5a145cc9a843d27dd085e019804d0912544c2d68517037a085c1008543077a12ac585421780661f9401984892a26145c1de840100661224a898475251a00cc2449513087a65140fc81ef9d8e3b3474c8e1f1c6e1a3c0748a8a822711d416f40f59c663aac0aa8e50806700cc32a8113006603d41278e851eea62ac1f1822081eb00cc7ba8033007e03d40ff978a81eb145c2838763315601ac25d80332f661224262872901ea07ba019c0330976130c20798ab0226145c2838c8b0ebe322c07a84891c6e0b547588e5302aa243a07ac48f091a0bbc07a40338976130c2078033042e01ac03f8240844301fc0358243091a123c1aa82ef0e7e088411782330c12129a120cc8b0a2e141c3ad83548467388c71a82fb1c5d08be7288ecb05f63a82110cebd1c9e0bec74f40f581ea25f411941ef93723b4a089c4c309765fd408994cb04ba68fc20741138066084402284c3097607bc0ff811283d31d84c9a4113af6600cc3d58267125a3a140ca97e72bae5ef408995d704ce5ef428b85070ec608840f48021045e0c0471d422f84fe39020f4c0450912131425d8e7103d1044e28b85070ec612247258e891d2a686c1a98112844309fc72241e9937207a470241139d2e0c046724033898612ec01981130c6a16242d09220822700cc23a81950a2a12342618507097611342be856d007e103c2cf83db0c6e4a6c1a34033b15614542838221089a0754244848d31ea044c1298e8508e610842448e251cc6399472480890065044e09c806b08e6062c28a85070442113412f848d00fe075423a8421091263d4089822f005d08ce7268ead05f63a72117c005014636f465d95611b5d044e7258e911d2e3a24715830102aa044a113c80f014600ba110c195091e130c25d80450a4601ec0f7d9dd081d06ce07482ad093d01de0d983a100d6084403b90f3074a06ca0dec1b700d506ce035821109d9068e199820e833f575c871418785fe0082081c72709a20c540814169ac4a034c095402d87d213340169a36826b169c02481b2813f1dfc3be84bf3521025607285d701c1019604f80650312496406c8095066611e423b806b006e1eac09a83c702d211c40c386c71ef615d47c4418781ba1eac4f289fb1506180cb108f4482d304d40358333006e14ec1078646826b025409a80370d5a1d7209ac47700d61eac032818924b2036404a803713aa295c363834f2d723ea204fc189012a027a032c0950312019404fc47700d61eac92c80d908f200dc09a90a108c611c464083990ac2067a032c47700d61eac0c4925901b202541998479006e5af401086cd00ca0f1c7bd85cb0ada05a2032c02108e211dc03587ab066611e401b86ad00ca195480b9101030d019606e806506960d244ee80dd0eba5bec77082451dad02560c4925908ee03c4387806b006e0254bc3809f030e0d44115418780d61eac0ce409f813e5dd204ac47700d600dc3d5809502a7054c33e40fb818601aa078c06b06661662052c22f1f79025629d806b006e183a039c0f515c1008612183ef00d6029401083330ada06bc0d88635001215a40b09a2e80430fbc010847700d61eac1f780a500d6090c039824307de01ac0528a23004211e404a971f04550256121867d04f20ccc0788095202e1dba052c0a507360fba078c61302c102961f78021048602940c483a6814b0fbc0108189004211dc1f7806b04861eac078822b07de0084850847700d6090c33982d70f5603c42ba80a5142103c61f7824301e21ab41d340f187de00840c3847700d61eac2bd867307de090c07d80a501e103ee1f7806b04860ccc05540f180d60b5c350856d037a03ec11f82271f09008601083ef00d6090c07884f721c503c612180f10442068c01086a90ce60fbc3508385005607bccf440f18466068c010824301e21ab4322867c81e30fbc0358ca901e20d9a119c24300420fbc03581a30ada0b5c27b422183460fbc0358221066615b2110c243046608848ee42338d5219cc052422180420fbc0358243044225b416b83ef0042090c035822112da068c3508673048208fc0de4221844208cc87242418346008433983ef00d6288c12182ab051e1a840de8227230106f6872911505320a4c7eb8e6921a9068e01086a90ce60fbc0358243034606f4052827105ae18d48ee8241045e089c8894241a1ca09048bf41bd80420fbc035824302420fbc0d1802100d6090c16b839d0c6a4b520d1c0210d5219cc1f7806b048609d40de80a5906a2dea010c3ef00d6090c19980a50aea008413c83a50bc902961f7833706661aa43398a23001a0d5c0528c1303462d3460b84dd0d7a12b431f959f18190d5e1f7833300d615b4309839b07320d441f7806b04860d5a052c3ef00d60ccc33983d901490af622287aa814b0fbc03583330ada029409f83a501e5029651183ef00d6) (ReplayFast.packedGroup 6 0x11a4580408380d601dc57f96af0f56020c5848065023a2c1a041c295160201acb578aff13aa0afc23c8afd0312496419a80d901062aca15fc295160201ac3d596af15fe01dc5868b070c4e197c3408fb8852b01ac3d596af00ee0a54238810a852b047457f42698eba0ccc047423d8d9a2af2112c48931bd03f6b3b80fd24262d9464041af842224fc05181ae840f0c8c57d41eb8e9e1d5c2ce800d034a131491c83c2834b4b3c0cc861d03d5018e03185bd08be0f82089c113000a0692100c33d065a565413441b7848600dc48781b71639024e04982bf04e506ee1db815d148d06deb808b1683672cec0028db2835f06ec5794193804232aa024daad009208947de819304763efcd158faa80930a9411e8239044647bc8c582430b7e483c0d78049324608020d7c23d0fca480c0db81af0b42481c32a81e71e7e06cc8aa4193b55a0a941128fbd0d16181411d8fab048616fc3f28fc11f6a163c1d482c9039a081c0db856b0b425ce47db8fa10b66064c35987890aca07fc3668801052a3b6a103c2430092081a164c243035e172c103d92306dd00d601a8a0283d3081c0f442bf812e49a2156c6e10db200941d5428f848600dc0028c770cb6031432941138226279a138d0a5059a275207dc76f034a057407d426f987a001455f425fa2f63c6c1f4917c84630b241658a4683a3074411840cd8c1a0f0a025c0cd196e14dc0258a2500e64efc2398b7d196a055e29980a73012660c084881713e5012e0668cb7001a01cc29b802119564efc0ab8b7d144a0024025814919861ffc6604157997e32cc0668cb7001a01cc29b802104864efc5be8a2508fe05243158c9102ae097c0b2c3ed0bb1055e29b84a522b600941e483af0ec103360068073144a68945be8149004232ac137804b197e11a465a8533014e09c406696cd09420ec4360815708da32cc26f95350cee1c4c3e0881b10f20f4425a888d08560594409841107e5055e010846d02ad09c637886f31986005464840cd944a01cc2348cb5014e68945be80211956052408480cd27b909be234846d00e62894d128b7d198200846558cb50c4609bc0ab855d2666481a137c021195600249ca8cc284bf330c660872d004232ac65f847307e1093645b824c84a71adc1fa80250dd109364eb80a9162108ce1768186843b087407041d18466451c0e88f328467077c3464231a22243540ec8f02842319b461e402980520c9a103c36f0462483c100d1d305f641720f4d16d206a0bec8c741a5822629a207dc11313f903c600684c9097902ce278996b05d20baccae85cd0df65192038c3e910b6217c4018793099a02a4038409f80d60ccc07883a5073202cc04f40f180d6069407d83330b9668d4a8980f1015600dc11a9a3504210696055803706b601ac1cc83a5013e0ccc059c6a705b502aed1a8076801307a400480ab00d60cd416d40ab801207a4d7e4009834a142ca8d80ab016600dc10083390b325ddc31280090d05080605581a50a160804a8d41a5815600dc0d28173015600dc0d2801b04f20244a8d873d04350696a0084e90dfa069492f820702661532110c54f07da1e9a103c0b3015607bc0f49573040d069605580b3006e01340d280ab040300dc0b941ef806e20ba055c20103de13a40f48221088a11fcd808735006e02ac00680b30daa1bf47cd844326220f5c02583cf081e04fc92f420189d21bf47cd80b3001a07a42349b010daa12720f7c1ef09d2088405581e9006e153c100826f049a10d41f68232849b184c2a79b010e6a0932119c3f72a350806100822183d2142c31e951a840302cc01b820105a21b5c103c33919b1080627480b301561bf47cd800d03d200dc1009b0131ea14b42b9867f0a2508067ba8723042a547436a83ad2a2611fc2e1840e83df02ac27486fd1f3602cc00681e9006e122424681a507aa07bcaee8221042a11fa0f7c1a509d202cc006848b091a1bf47cd83d50b8a618c055862103d20804d8083390a2e4bdcd3a850724be66dc0f78037283604fc4208371046608bc61483b684030754c9a40ab89d21bf47cd81e9006e0afca8e85b1088a15ec19c80aa83df07a437e84e900d6565c0f78f9b057d07be059803701e20d6a0b9c2410c9102ce91885c7001a07a437e84e9006e153c0f78207016608042f185ed065e144c1208405091a4d041748103002600641f0868308d205ca120c6190c1a006a0b9db01003502ce10381ef2462097c10381ef246207a401b873d048213a4285925f0e7a147428b820703de48c42e3800d03d200dc2a78775073602cc0b9825281670e6c2a79b010b361844c5880b31fd216ea12fc1e9006e546c94a92a3084a15a432442538c920dec2d0845082e7153c0b986490b7616842894241a53e4a8c2128648840f48c40f482070482142c2e4925e84834acc97b41efa46200340f485eb0bee11ec95981e9246217ac2f0800d0a2609042fb84e90b8e11ccd808037003607bc13a424188da4972119ce411c7e0bc471e422f8e3200143dc41e988f266f40f44217869a2bea0f4c1e9087507bebde8c67246107a623b803700d601dc32587ab04ea0624c9641bd80b6008a089c1bd022628dc4ea83cd01460cdc4f795c314a906f619483cc822700dc3b384f913bd03d6274803700d60cd41d2827901e2150c2e5831c80a71864358404d8a2e))) (q (ReplayFast.packedGroup 6 0x1a607a827700d61cd43be96d30c3a5f74011833b018607d410587790e06132c267854f001a04e409e853f315e5d7408a817700d104f607a82eb0046093c12196870436589c0af40c384ee1cd407a806b0efa01fc12480370d62030c6be96d301462c1a08ec0f500fe092435880c30215040e12783868187030c90492070d1646ea07ed72733021dea07ac0f5102903e600683ed0a5503d6199811c81e33ca417b8ee8818765b48df86890d1e4702060c12d0aa24c82055c24301073a8c73b82f71ca501960ea875c80c7085c6a5405f83f215d2029c05304e900a601b8189005253f4032806b0f5601dc1704029ad7a062492c80d90052027c031805f052232ba02fc19300d62bb41c18aee805301ac0148349013e020a014c02900d6017c05540b58af65a92055c0ab006e0624035822b00d602d419982db0cce01aa05ac02900d600dc19981b1018603c400d809102c215c412080b50d6211e42ff40b5806e0904035855301825eac05a996d234d03c62228076818700a40358037066606c41b44065805201ac02fc333036100a6035805f00520ccc2e5402980ca00dc02f85ab0b4e01ac0c49a350f56077419980f900510196078803700be16ac2d3875d00d6030c23b8065004201ac3f283330b9618d406c9a2d029a646c1a58b4881e3017c2d3806b066a12cc07a94fd0aea00a202fc0ab00bd018e67b829115d5017e2b4806b006e0874035803701c9012602486aa8067176c121402380c6008c198995c80470ce419b80f1027a017c031833900465ea427883e7066e0cc438f80f1024605142a882770daa1d5c2d5944b2526003401b80fd0f06547424e817131ca00cc24140fd806e042c089812b04620c240ba91b280bf018c19c83370662008c13b80f12896003401b833d119203dc1be812b041246ca011c063066e0cc40ac802300be1a1c00680fd02060df207ec0630e460cc419b833909e200dc38780fd35461e0c09540fd8a4a0be202fc05f02720cdc19c8243006e062c16f81bc80bf0ce419b82df070e008c0ac807f04e6018c3918331066e0ce409d805f108204f4078405f86722182011c15900c61c8c1988337067209840cd802300be042409d81da80bf066c1c3402382b2066c130807f06620cdc01b833d0046044c095805f021603dc57d82d51609017e03187230d62048c198833700c613c400682770dba1d3c337837d28ee1bdc0bf92ed0a3203f40a2402380c6003413b88c90336056413080630e461c7c1988337067213c401b82772a3a39ec113802304de08442b180a304e1008e2a8800d04862104183803b0866520c16e99d31cda054402f8022833705641308337067204e40cd41bd844e0aa20cdc0370316090c05982090551056619b8814827b00dc13780a31565040e464827681e3018c40a850e811f090c01b828080c709dc0319471067203c494690e1011e0cc401b958302b204f403f825b0a0a0414081818102560a2a0c0c2432402473417d905682070ce42788109027204c4c55971128ee5eec14584d30da60b4455a4063867203c40478063350a066c25e4063867203c4ac1833102b204f412d8243068a0cc419c8063011e00dc081413da526090c2b685cb03d1040e113837a81e30ce404788150486151403f8505066209b4031833905d615ac2b985790df603c408183f90bf9018e19c808f066200342af881506fa018a059c037037d018e01b83310672023c006855f016604ac03f810528ee04e4031412b837e0d8a082c50d34a1018e19c83310e7e0034278855f011e044c059812b024601fc28293fb048604f4175810533aa15ac2bc86fb030203c403184d08257048c006824325264a340ac825b0542520c157813f007e4bb40de812a855f0abc15f82e701d20b22173cf311e6e165479242bf9f5e0bec7ce42af9dce0abc81d42a1827204ec15040b3801a157c19c808f02260cc4121803703160a2c1bf80b3217e25bc854929304b60bec150813b201108d60ff863a83bb4b0c0ee823484d31b6437083aa846b08d4035426380d60d3c00b425794fa18e20eed51308e64a120ddc76f0375075e049821a839f098c0e7836103ae09a20e7c25703ba073c15f42e5867a0b8e07b8afa85af16a410642d5800a0cf41668773071e13d43f987fb26764d9c17284a90ed62c32168c33d000203dc1458a0117450b2e002921d109e1ff42da8ab2859346c417d9190858b090c01b890f162e544457941b7836e2c6a15fd02b22720bec8a84295802658e40944269a242407417d90fc8427005c0394183960e005c57d82cd06be060c25484dd09aa094458182130fe61fec99d936732665c6458688a71615084e00b839115f5060e00b8afb06be666a00bc3371612020c04f8b0506522bc426e89d503064c7c00b8a9c8307275419b8b090106027c58284dd06522bc40c18b0b33160b8c54e959f15fe0e54c5d4183866e2c24041809f160a0ca457898710041047604782768107020c582832915e22c2426e811d030601dc57f966b108e20f456f986b2f2a2c2c3608268823b2c1c0418b051612137408e418381062c14584832915e201ac58695c3153a0a5432181830246084a14acb0d16120ca457884dd16161a64173411d961a0ca4bcb8af08107020c08e818929f904760418477161227540358b07058a2c342398afd0932) (q (ReplayFast.packedGroup 6 0x3db40199077005e432c03384210eca219c3e699b3039a5a7cc494067806e57fa017c29321024b2486381df0d12593a00fc019002200dc037802f003e205413b826100fe1cfc8498ef920ee4294c0c90c912e6164c3e9878b04fe48d43b28fd30d1e1a2c21090c731a6432a017c81504cd007e0378037031600440068243010e098403f801f011a023c1f690b30272019c2ce82cf32ba0aa405986a3005d019e0378037031602cc043826100de00dc0c5808f216601a400c820d0272023400f807f2da2008c006824332ba02ac15494830a46019c425802f2d6a5fec35a86b0811f04e40378113003e021c130803703160064121808f02ea6a74154809701ce03c4784408f811a007c037803703165b44011808f091e520c0a780930dce1d3c5b2838a81271ae4011853d2c8e63b43a784373561023e037801f006e062c19e80f7048649c444f97fa811b007c043826100de00dc0c5802304860cf48e48139011a49c41548093022603dc0db80ad058e023cbfd812b065a2aca047c33d01ee008c01b835d011e0302049c08700fe007c011808d0dce1d5c130806f2da21d3c09c91c924e202ac04980bd02820f3cb139a13006e062c091800d216601a405d81710a3e590c20f92970b761674b3a8423256902ee00c80370ef603e42f7859d204e65ea046c01f00de139c04680c30441023603780370316139cd09801f010e098405d808d3096030e3ab835481770cf407b8023006e02ec1ae808f165a2c6c060d345168102ee273807f0246004400683c109721434314408f806e059c1ae833d01ee006405d832d063203cc04740bb89ba1b0457c9aa90e2d023e33693451571007e09c808f010e098403780370316090c00f85e70176050406180c101f642cc07a81130946039cb338fd881f7090c00f808f23920ba207ac0230032090c19e832d21660c4c07b80f3047a2b0a060c0c30486021c13085e7002205ec037803703160c0c13f80c11f89030e121808704c2179c008817b00de00dc0c5827f1ff603060ba827c811f01bc0478354817700641218f091dd20c0c7a0408f810e0984037803703160cf430a873707da044c07b81390046090c01b801f0942179c17581b7065a0b1c0b182cb1579021e40a806f874201ac008806f2bae0e7c0474019803260b4043806b073e0e84047c011212641dc10f90a4810f008c043833b003204fcc16813b0022090c849829b06260c441924087827e004410281f30b49006600c813f1ed900ce008832b0065006609d80bb00220274043807f003209cc102808f00d6090c01b818b21260a6c35c95310046430419d8313353d02ee09d808f027e043c00c8386812f1774121408f8032090c09d83fc810f0064008809d065608141cf80c880d3008c19d403380fe09ca00cc019336a00fc0ff81b5027e159cb6d84fa8033004409f9092802300cc00c8011004603d41278255049201ac1218069010e03cc19d812706260c8404791c501f6050409c97b10156007c2de8640811f00cc00c80f50492093c04380f3004601ac19d831900d2004416c9730810f04fc019802301ea01ac19d8019049e09240438313314d021e09d813f01ea040a034c0330022008c07a8277049e01fc124806b0486048c034833b027e04ec0a189a3023a021c18882010551021e091855102fe51dcb12805b0a32041405d807d0c8101a60198019004603d4127824900d603cc19d831306320c840348141027202ac0604069824600cc00889a302fe471408e4033802203d412a824900d600dc019832d025601a4105811306fa1afa034c32d002203d40198123049e0954124806b023a58c44d1929702261714bb183088067008c07a806b04a2134c019833d0022000429480f504ee01ac103824f04864f441858d43108a1ecc0ad810909420cb4cae8684806703d40358afa803303d403584e300220cf41614011804603d4127824900d601a408a80110032048c85980fc8033004400c8567018615ac08a80f504ee01a439a854f0046093c124806b0486023c0438841067604fc09d8709274a1874a9881cf0eae00cc1fb408f802200642b5811501ea09dc03486190e6a153c127807f049201ac1969297041a0bac09d808f0eae00cc0eb40118032159c13b80690e6a1a0c008840d03950066034868300220064b61832d2901006613b873501ea01ac034845b0c3203e408a8023049e092400c809706f603f64d192970675025e13b80690d06187439a854f012e62bc859832d010d006609e80f504ee01a4341861d0e6a153c04b98af2d0e006408a824f0492090c07e81ce827b03d413b80690d061cd42a78023049e01fc1248757044a024a043c02301ea01ac121833d010e069c0ae814918824f4461d411580d2186407a806b027a0454196814d06f603e208ac13d04ee03d408a80690b72030c011824f00d60cec38493a50d060c44b43808e829b15ac09e80f500d258c412a824900d60cb410582eb037603d4127832d027a0454035824302720a9a09ec0f504ee1cd408a8615004601a430c806b001a00dc859833b0d06006407e934103320f6c2f48484822b01a430c8277001a1d5c2ce83c30349030e034861904ee03d403f800d04d264da034c2770e6a5f7401180f500d60cec061820b0ef21c0c175877d0a9e093c12196d300d2007ca96817103d5) (ReplayFast.packedGroup 6 0x660ec802c802700440ea819d000610fc009873908d202e400c800d02320ab400f4013802207540ce80b701721602001c00308d204e4009401983aa07bc035847702361a04145837f0b1a47fa009c01103aa067414a800303de01ac23b811b262a11cc340838105b2016c00c91fe8007004410a8011002607540ce80b708421cfc033800301b604e40944003802201ac0ea819d0e7e108405b801300ce006c23580ff05be04e41028011000606fc1ba807280cf01ac0c580d707020b64844906d217a3f3c304808b0321017600887230eb9016e5848b0d15fa50641e6404380226b5a020c011016900ce7da822d230900a601483cc806300440198675006206548d38041035a12b4021917904fe3fbc46580dc80870044b188fef03ce434a020c0110092101c090403980223cba01ac011234d00ce00891a700663fbc008828504fe4514d109178806700448d386752d3e03748a288cb00220a0c8ee40318022010c019803101261a1c047910f1fde3cbc015805b0d4e47c401a961100824514a8f83b4806b004430280c90b265a1401c87d108421e6c14c917904963eac01a85fa80b700440198fef0062469c1468285051247c48a2925323b9010e021803100b600448a296c72db20c641da405b8022010c0198031012e016c7ed805d225d016e008805a80bb0044146914100b74b843244043802200cc021809700b60a7c14291a280b700447f682871fc1010e0dc80330d4e010a020c011008200cc02d81d31faa0a7c885405b80223fac14f91e68083004401986a5088d00ce019804100ba1d9c343808f00ce0264030844f0022443c8f8859303a6181402d813b23d621c443790510f9a20fc80c855b0c5a47cccbc873f0b3a1c8c94540998022140c88740618022029202ec011037219d402e86a513da443a02ec01100b9010600880310132010202ec27933120172020c031008100ce01880ab00ce00cc020c011228a39a403088392f465b5c0ce4033802202ac01980930ece1a1c04780410d5e443c8f88f2f23d618144b980390f921f4c210883b0fe2016c495850080b7181405040418022443c008805b015600c4343808f063e47c40ce8fab0c0a681cb2b846f025e010420440ab8d4e00ca052d98900b6681c0ce4033802205cc008827900660374bd1846b342500ce008801b103a5394018827900660fec035833a814316dc335409f8022451204cd69f2289025e008817281230044887405d80220172021c01126a500c6008809f02e600440498097013e00cc035801b01220264052803101560284cc7821b0af202c400880b30016010c11940b3817a008400882eb3506061c094801e816300443268047092902aecc482d68063024c04b809f006602640e6808f0bea00440c7847d234e443c8f891e3084200c2052c011013e17cc0498097013202942fa80ab317611f2055c01100360244bbf821a814b027c35840a1802203740c58fcd216e0a3484b4033802200ca04fc09705a6175c00880e105a5026604b846b11aa004404b80990036024433a821b0c36611ccb8409980220264169801b00d619d440e809f2da627fa04fc01101320b4c00d99590ae2207433a80d529ca072c13591a6813300442b080e0812f004413c80e505a500d600280348127024c0089b1a81270044238809f01ba3fbc38c822f000a13fc1db408f802247ba046c0110a765db439a81e3011a0014c5d824d0f56646c010408d8022152cae480110a966b52044c01121c5021e00885690ace062c29d976d0cf604e40a081330ade135c2a6833b062e65e41f74063b04625f4031407fb46a1eaa037c011024101a6008875c80cf004404a403780220382019c5d7003500be00880e4804f009c8c582451f19009e11680a4804b0044024402388ea21f200fc6070231006600282ba8023009c1d08815067a009c01b818b005e03dc5828011004e00dc19e818b005e0b8a008c019067a009c01b818b005e03dc089801116060cb4165401180320d5403f8023003e0044006833d09ce14fc0128033054a096c1c987fb26ce64f47b980ad04b20f243ad82ad082e185c22683bb329e162a019c011013219c200cc33d004e00dc0c5802f01ee044c011801f003204ac1728033054a0bd40ba86be80670cf49a2838d05aa02b43fd810b26ce11d45848f7325a22c92017c355005e007c40a825b003200cc18483cc8067009c01b818b005e205485983ed2da200340ba877b0efa1aec26285c100d200cc0d684ac806705d40b781230046003409c8069020e06ac069947f0eae14fc0c0828f109500be40a8355004e00dc0c580b3006e2c140138037031642cc011801f00660a9403f802f07da0cf403399370d82212c57d83930fee20f403780a135a25e543778d07083a1de2037c02304a1019e01b8067058a196a033c33d08a900be0138037031642cc0118243067a291c2058431000a1bcc4ef930330e2028452789e50d8264da013c0112126007c7b6833d004e01ac1118704804f09dc00f8f6d00323be440a80271fa6038c1e640278e7e006477c80112126007c7b6802f04b642940748113214e006477c825b214a03a403f90c90e7e009c0089093006e019c21084272186544cb0c841d326d019e304808901621e743c5827b0c6242042c39455218d00be03f90c900323be40089093003e)))) (q (q (ReplayFast.packedGroup 6 0x39400780c3011a3504003802908ee037c00480e90366356c3159a151a2601b4079c32d007d03a6003802908ee03a469f408d800e11c423b8009011903c600384711a8102365e18bb906e62eec5de808d2b962f12074c0a733060ecc40b909a81cb001c57d40a1801a0282007c00701ca001400780c316160f34a0d8167056a00147b9884f0ffa284ca2f8af081cb003c07240e7800e007c58940e5800e352c57d80a32836059a007c007001e0f340b3800904a2039457d800701860614073847708e234fc6a09259014e572c6a140e7800e030c26f8d470b9e039c6a084691e2a34fc15c8cfb0c46602a073c00707b90396003800f02ce3c54003800f02ce00241288005079a030c57886f3030a0384583847715fe4964b928b0281c30ad400284df0b9e6bcca158b010c4611a457f408580da00fa007c00701462bec00790b3000e001457880c10799003e06d8331000e036c04280050012059c018800e81b7001c12840bf868602fa06cc00706f9030e26080c281a3129427093e300d210f4d4a408d800e14ec05580b90d5a0232061c0071a79030615a844a8133001c0b6403f800e034201dc03b007e0262048c06d01210226003808881233ca477482f3007101fe938809a8063024403f94010d3e00c2048c007001a157c0314089831600aa03fc007001a13c42af86fd08721ca408683310a9e0ce40e283ed054a0024031807f013e06bc00284411609020604082f105fa074c855965d2015020683182f105fa41f4b2e8ffe80ff001cbff4077800e2c44051808080ab001c0b3401980aa0062035d1ab1e3e0fa48d44065816215ec0124043800e13f2016c00706f5005e0218016800f001c016806500d615ec2eb8632808b161410c80c30f5500b6032806b005a022200bc077002e01140484017802e5e3a03bc035002e46fa032c065000f0624003406580ca01fc03583330a86083cb4e8135000e01acb4e80770c1611dca7e80d90b2e030203fc06b00fe001a06bc57b01610356045824524050046008815280a70044029404d80220132069c011077d030e00893ee8183004411440bd8022224205dc0110c8d02e6008857e816f004432740b580220632059c011042902c600890f2815f004431240ab80225db2052c0111e250286008846681370044cbc4099802209e204bc0112f59025600885768127004477d408b8022478a043c01123bd01e6008876080e700448f840678022067202dc0111f55014600891ea809f00447f7404980224772022c237011d00ae00890ba802f08ec19f40078022014403580070242175c024400780a2016c0338007002e01440358067004e013c3d54007802201ac01380450b5e00ac7f7917903f6001c12b8d20804f0044013960c80cf016c032c06b066615d202dc01100a20254035405180a2016c00b876c80b701ac2bd801100d6067c8794017802e098c0574051834601ac03b857b0039013e008806b0a82183c0d1801c805b0e94008830c803f00140518da480070044001864301c1007600880032d4a111400880e10005006e00896a4801f060c57840038022075410a801f000601ac210873f003611a40078167003a0b6200dc01103aa085400f80030842006c39f806b001e0b640358167003b028c44f401b802201ac23b8215023611cc39f842103aa000c00f800f0a821d8428885170eba006c15284eb277e4f0c1458331065a588c09f801d0c02094c0438116801f004482b91192302477400791fc803f00440358215003e0cb41be401f8022075400d801f08d601ac16f401f8022075410a801b003e1a9c340401f802201ac10a837d03aa067421f80030172108439f801f005a0a641498011033a01440278693032e3f62027d059009d01468aa81971fed013e00885930eca219c3e681a9062265e2016c011087e0754210873f240a449c90691f120be013c1ef401fa31a00448bc81d5033a10fc00184210e7e43a481a9185231641242c886050cc9007604d8005188630d462084991871003ed749048800700440ea819d0006003c008800d0a4602e408c86dd003a0ef2007c01100d607540ce801b000602e408c84e704b2003c16980650676094c99c401380224ce2007c0110a820754009819d0036000c00f80b90232139c12c800d0a4602dc232802d00f2014410a8011000a0034035810b113e1d843ae8147001e4a94cba805a80a3004403584e704b200340ea85410ca2196c02880a31632019c44f8b1d0ec21d740a39419001e4a94cba8b0e80cf0044051806b0cb61cd400a83bd0ca61b0436c86f32f2a019c8298885162613cc410943080a301ac0b3402d802200b200fc00d0a46014405c8119087e007c36c80b932be139cd0484770aa202dc006846504b211ccbda843f08d201ac09d95db03aa07bc0358477023602dc05c800d08ca1544152842131661a041be807306fa0aec04591491e6a47d400c91f88117212c6a488571a9a126469e4073800a068434d91fe80cf03541ea8414803b1ce4288811909ce096409283b90791004e008801d03aa01ac009801b05be01ac19681ed03160dec18d402d83aa01ac016401d83aa000c035801303161504033801100424a9400e95c480cf00440ea801b05a60034035819d000602e42a08119003e2dcc273825906761204156406580220192016c2df0035) (q (ReplayFast.packedGroup 6 0x5340a0801900aa14a4a3d4019800a01aa009c58d0215000e00c8003002602ea00cc01907fe000c0324019800602c400182bd00dd004600580da800703240fc80990026000c2c280188007000c3d580108037131cbb440198af601e2009c027013a006c017801b004e14fc2a09513004a68fc00982450046032405481fd03ca481c8aa80d500323cfa012c02700360274012401b804e027400d80330082169c11a401b804e027429f85412a26024c1a0801b0d5a5b2a019c027002608fc04e80330682006c784966500a23f62019c027002608e404e8541008600cc8db86ad125d010e013801304721d4c29f8541008e470cb5c8b27092650848524027804e15043d540278a76009c08a8f6c804f14ec01380a30086016a013c05d00460a94013853b0a7e15042908509121e0204041921d09aa2114427884910321ea443d804900fa01c402f846f02a6052a038c0232ed601ea02fc0270a1214842a0853b00ba020c29f890f09aa48744228819109221ec024807d01fa030a024c0830102008c152868726ba5f8c32e841301f60124bb3405db35e008a013c54100461eac1608f9902ca15043d58026808f07e4064404596160014023403788de003a00ec4ef0e12049c2a788392b624b040b7850b0a2e03a4c72401792fa0e22005c01d00e601743588071002e002c19c8851015d007600b800b00e2008436e824b04ba00748e4967700fd005e0398071002e00dc013c02700be00ba01bc5f9008a00da00bc0170bf20092039c16b0c8a035c039816a80e301a40b586430f5601a40b5807100e70ce4064407180d2035c0b54049818e052a01cc4ef018500d654d800500ed004e01a80390026012404c80bd0f55012601a80c903e2012404c403982c600e40b0802e807300d401c86ad02c5014607180228073058c0098171006a1a9c047816d0072057c0ae808b00a2016c04f807300e2177a0b8c59f006905b601a81e50191059635680988027004c01a80c902ca07e4017401380261eaa0b3c6c718ed05960b08163813200d20b0c6ad006902de05b8005166500d601182ab006902f623a80bd0185057e028803903b2027a0aec3e3017a004c9434049813e1a94039829f009e00acb9b829d0091056e2e7815988da030a073c0e7000a2a92066c479011902160f785c70b464e94066946880532cd400280f0803f00a404280c2800f001c00f4157800e215a025c0070095054e00388a082a3001c15b4111800e04420a7c00706b1046e003811a829b001c0df4147800e0fba0a2c007072d050e00385388283001c2ac413f800e0e8a09ec0070e6104ee00382ba826b001c2144133800e2512098c0070dbd04be00384968257001c38c4129800e10ba031c00700c504960039aa28243001c4dc411d800e64c208cc0071971045e00393b4822b001c0c54113800e2422064c0070191043e00382de821b001c68d4107800e3682082c0071b2d040e0038cb481ff001c68740fb800e2c4a07bc0071b4503c60038dac81cf001c5dd40d3800e344205bc0071b4902960038db6812b001c6894091800e33ea044c0071a7d020e0038b168103001c588407d800e2c6203dc007153d01de0038b9280d7001c5d14067800e2df2030c00706fd014e0038dbe809b001c6a64047800e352a01ec0071a8d008e00383cc8027008c00987e50081008e3f2802f0027004c1ff844900de004c0fc85428027112402380b70892011c2018036801705ac006800b067213c403486db006203c401e804d00ba0cc400981f707920f1402980f70d4e187a009c007007e00840b58069012a6574009925521f2008c041403d800e05ac0058339007e01a4018802107ce019c01e85f108f211bc198807b00fa681cb6c813f03920df404496bf010241b201ec16b00d20f9c01e404d800e030c19c84f102d601a4018809500ba0cc40058061251a013487c8007000a082401f81a106fa01ac35380f713aa097c0368f3505263c42030c16b06620ce4033886102d60cc402e8339006200fc0058013800e06841be81d08017001c19c803f0062291c005931508f2506c23880c307021c6406e82d900da04fc76f400b800e291c19c803f09e205ac0348021012a002c00980c300da00f4030805d06626574041979d01a63c3477f82f31dc901860038339001605ac009803d007e291c061806d00d21b7436a80212e2201741988139242e070c0698f0d1dd500f60b580690dba173401e816b004201a4198813f257a0a6a009c007148e00fc0b58069004202942f8846f066201dcb6c8061002604fc044871901023f1a03bc00708de291c01f83310dba008403b965d2e2232040e180d31e1a04c409c81790e323f1a03bc00709e2004c0c5814528f20a6a005c0070672291c0b580690db65ea40da83e700ba002c946962d0026062c4b8400b800e05ac03483392f520f9c36d81b500160cc495e803f148e008404880c280270cc400380fb08de039c06784b701f219a4329836d067200fc25899e10e561f7c009878d2c2e01da07ec00700ee0ecca5486c100d218840b5824d085903ee00381c081f3001c58e80a31b7d03de00380c9048d03d60038857160103c6284851b00f103a6384812d28b9037e23980c2811b001c0078ba3000e0234014847701ca0024061814901e2055c6ce862b02ca343a046c00708e2) (ReplayFast.packedGroup 6 0x1c5408486c10d9204649dc81930206139c09b4025800e00a4384801f024e007400284ef28ba453c19886e702423b4a00fc029000e0cc400e80070e124c6400a80db18ee493c0a3401981b6011c0b3401180020044002801f0006012400c8735016601ac01e8089028a52d40114019800a013400c801101ea001c238810b00464cf437880218662036a00cc0010031007e000800500d6008c00e8471008a14d4002803d272a013400480db08d2022405386232c161e84a7580470241003e074800e803b00440ab40018022055c0a68185000e3c5400680a3000a11c4085802300020ae40318111262a11b406d80c3003a0d74a0c804c803b061423680c31e2a11c4085931501b6173c2758023025a1544c929a8b02d20cb422f8519007e043c30084d100da3c8420d803a8027003c00e94f880230044009814d0229004e00980110299004e48a802280230044009801f004a01142a983d300410096022810b28e6008a00fc013008a009406d8011000a007c061808d2936046a00fc02308f2004c0228011000a51cc01e4013804a036c008844f000e001401a803f002607bca2f804b0c42198c15985d10d2a21d4410812b2ea1004e01a803f004a036c008844f003e042c00982b30ba201d40678022803f00d401f801108f2008c06780a70562007a025c53b000602e408d4035865a001a014c005009900961988006803f008c00f80c301da50b44d3401180460044012810b000e050c23980c335e6526406d85d3065e00fa012c0110236050c00480db00466bcc06f401188ee050a003c00500220094066800700220094011847709d600140148185288a0114097803501fe0434257977b01b6208c998804f012900d601280070022008c23b8005006a041c0208657115a209c0be8042806b0044012847709d600a40c29445025e001c0118005006a4964052804b1046013e053881921360ecc021403580825dec9d386568053001c008802508ee00a401a813f029e010423c92b9018500a60038011004a008c23b8005005256443e188270096041c33480410f59012ed2d804388f2030a014c007002200940118149019e11dc00280ff021a14cc209866900821164c3940278cd268f2008c0270235001e013811b0086030c0028049009611bc05b800701a600a407395a11cde137400880448097010c061846f0092001405b800701a6039c018944f3102036a024c47101e9010e01380430092012c08584710051012e02483e3004e0014046803c8093010c013804b0092137c26d80db006235f2024c055000a0244294804307c601242ab884324d6513c00c404b87c601240028053021a55c409f4049800a003c07c4043808605343b38061009200d41b681152181012602a81490a5256740114043804600140138767021611dc2388105014e0f8c0218185023a322492c80f708c6559a021c005004e1d9c085847708e2041405380d306da1be4020812b01ce0524a27811f0f5a5f843e08287270a0c3a020c72b0e5a0114019c0030b05009e02180410282009c0128049018600b401180db0d0e31dc379804b06d652d4a2787c1107a00ccad98044806700140018033010a02cc09a404b81b61a1c63b80c5000a019a024c025004605040218041004e012c09280488097010c06d802335e6173c020868718ee13640a086f3004e0094030804f00a2513c3e0883d0aaa012c389405181ce11a40a7404fb0c220cc025c0450d82171a024c0db28326bcc2e7868718ee136437980050092044c09f80e7010a01142349861029d012615c852f090e15240a4811f0196513c3d184e52fc21efc3e0815507c9010e0208027004a0504002800900c2577c02180490186008ca5a944f06ee1f0c08388270dda11a407840498046050401280270082002403080432bbe0014a5a837708e6041a021c0092bbe04fc93a88ad104e21ec02180c3121a002409f802301d611b4073404387c6002409f86610d0e00140118133188a1a5c0738469026204a404b91f68083010c061802509c212440138141000a012402880db0de6173c26f804f1e0e5b34360810900961c4c41e805b008204e4982405b81b6030c26f86f30b9e1b043898887264a1fa444287eb0d0e0114aaa834d30de0a5c0438305029e4fb4abf40518aa600140049a09000201141a6804a809f010c02492870762030c013802502820014027804500961294068927f0796638404d404f8b9e011ca9a87c110362274a74944f029d0126012802700920014234843d087e03740958ff71e8e013c0aa8fc5093601a47fd87410089012602180c3004a008c15c802702820014783804b0092000c05990e12bbe036caf0804c8093030c2a98687008a0f4c1a6800901b655542e7862e808f0014364804a8087009c0168027024a0094013804308da0372021c46d000a04ac7f840418f8222aca279275027d00ce343846d01ba04ac09d86811ff1009e0128027005f506c0224027804a009c004800f0e7e008c0028123030a37cc0318117021210640444027805e00942a981410d0e061408e80c7004e1182017c02f01b600942a980090282047406380278066078401340338e7e00140a8402f804600940a086f30d8e00bc061800f1066173c1328df31ac900be012802f08da03d2017c023004a51cc0028df30111009e19c803e804b))) (q (ReplayFast.packedGroup 5 0x9400280110012036c006800f003a004c07a815902b6001c02280150032007c1f697dc8033188c001805501b6137c34380230de62d5407280a7003200a4a2340158006015400980f502b2002c01280050022002406d800d001e001c0229861006a1224311815b003a13ac011865d08ba1a44b84887500020a8a003c4eb0a7602142e381ef000e19e422e802d09165c22009c00300aa003c00e800b004a0014008800d0046004c022853b010a07bc003835d0c421974a428e0910ea039416686968027008c00594730049003e001805500160094002801109d6008c0c29305008a003c0ac947301e9003e001805509d6061498280450012036c0118f150002007c07286f301c1002e001805501be11a407a800300aa0014008800901b66bcc01140058006015400280df000a000c02a80250086056408d80f50002002c072400580060154002801f0ece008c06c836d001e03d4238811b06ee198400e91ff323e0472007d2e3004d001600280208017008c166800300aa692c958802f00390016002800300aa002c00e818509d65114031802a8017000c02a802306ca03cc3789741301e046c3f980411149000e011800b003a154c007801100020404072800301b5002e00780110062008a001c0030015003e2a9800101ca000c00f800f28be008c00080e50aa6000c00f800f002a00d490e884f0ffa4ea400e400f8aa600040728003003e0114007801d022a0cc436280da801f008c00080e50aa601142938003003e003c01c801301ea033c1f58a16801f01142a9800101ca000c00f801b07a2130c01b800f01e9006e1bc8709024e153cb3e84d129ca123c246801b2e860cb4b4f4037804600040728553019e000c00f8037006a4874421882107d6115a01bc55300020394001801f004612242739709028e0fb41e880bf003a003ca7280f50cba5c6406795b48063028c07280310079004e01b801280630cc42a98031003d00d609e8b028063000c002400b8662007a002c00101c9000e02a8023006a0014005803101b61374379803b16064874423883d289a56cc3608003008900ee01a803101b602840608044801701540118035002200ec022800b007b21dc06d403b802200149968212806b00140c140298a6253aa013c36d004d000e034800302d500960568088803f015c048401d840601aa008c1c70099001e0018059015500060028007000201aa003c01100aa007c00380db0202008a003c01f1cde01143b38007024e0074380800b0216151cccf80c31086453c90e993d1855007e29480250186136c2ab8847107a211400f8045000e0014198832d01b600fc03185d52a9a) (q (ReplayFast.packedGroup 1 0x46c002801108e203d400480db0046000407282b5019e11dc0128043190e00fc4d3882b0f5203bc05480b5095a0d743fe873f002d001e00180550016) (ReplayFast.packedGroup 0 0x18055000a0044003811b0002011439a80328003000c02a800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38607 : (runProg 6 (evenMask 217) (s38607,get4 s38607 0) p38607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h64 h72 h76 h78 h87 h90 h92 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7175 u16 16),(R u1 Z3 1)⟩,⟨(R u92 Z1030 92),(R (R (R Z4788 u29 29) u72 72) u93 93),(R (R Z7817 u64 64) u128 128),(R u92 Z1030 92)⟩,⟨(R u104 Z1876 104),Z5312,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2679,Z5854,Z2679,Z2679⟩⟩,⟨⟨(R Z190 u72 72),Z3848,(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u23 Z1152 23),(R Z4891 u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u104 (R Z2099 u72 72) 104),(R (R Z5463 u29 29) u93 93),(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,⟨(R Z2837 u87 87),Z6404,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z443 65),Z4190,Z7442,(R u65 Z443 65)⟩,⟨Z1326,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1326,Z1326⟩,⟨(R u45 Z2311 45),(R (R Z5656 u29 29) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3035 107),Z6784,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z776,(R (R Z4543 u29 29) u93 93),(R (R Z7611 u64 64) u128 128),Z776⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5239 u90 90),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),(R (R Z5745 u29 29) u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,Z6960,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7200,(R u65 Z32 65)⟩,⟨Z1097,(R (R Z4826 u72 72) u90 90),Z1097,Z1097⟩,⟨Z1943,Z5357,Z1943,Z1943⟩,⟨Z2734,(R (R Z6028 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z256,Z3878,(R Z7340 u16 16),Z256⟩,⟨(R u23 Z1168 23),(R Z5064 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2204,(R (R (R Z5599 u29 29) u90 90) u93 93),Z2204,Z2204⟩,⟨Z2870,Z6518,Z2870,Z2870⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4262 u90 90),Z7481,(R u107 (R u76 Z542 76) 107)⟩,⟨(R u92 Z1395 92),(R Z5162 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2329,Z5679,Z2329,Z2329⟩,⟨(R u92 Z3087 92),Z6824,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z904,Z4589,Z7656,Z904⟩,⟨(R u92 Z1663 92),Z5257,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2552 113),Z5767,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,(R (R Z6991 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7236,(R u65 Z65 65)⟩,⟨Z1113,(R Z4846 u72 72),Z1113,Z1113⟩,⟨(R u104 Z1983 104),Z5379,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2773,Z6134,Z2773,Z2773⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4012 u72 72),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1215,(R Z5084 u78 78),Z1215,Z1215⟩,⟨(R u107 Z2230 107),(R Z5615 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4432 u90 90),Z7536,(R u92 (R u76 Z610 76) 92)⟩,⟨Z1531,(R Z5184 u78 78),Z1531,Z1531⟩,⟨(R u109 Z2363 109),(R (R Z5710 u29 29) u93 93),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,(R (R Z6883 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z982,Z4703,(R (R Z7686 u64 64) u128 128),Z982⟩,⟨Z1774,Z5273,Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z5783,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,(R (R Z7036 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R (R Z7292 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1135,(R Z4863 u72 72),Z1135,Z1135⟩,⟨(R u104 Z2032 104),(R Z5437 u90 90),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u23 Z2796 23),(R Z6264 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4150 u78 78),Z7412,(R Z352 u87 87)⟩,⟨(R Z1253 u72 72),(R (R Z5117 u78 78) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2269 107),(R Z5638 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,Z6744,Z2989,Z2989⟩⟩,⟨⟨(R Z697 u16 16),Z4508,Z7574,(R Z697 u16 16)⟩,⟨Z1578,Z5207,Z1578,Z1578⟩,⟨(R u49 Z2490 49),(R (R Z5729 u29 29) u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3208 u128 128),(R Z6924 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1008,(R (R Z4764 u72 72) u78 78),Z7778,Z1008⟩,⟨Z1833,Z5295,Z1833,Z1833⟩,⟨Z2662,Z5820,Z2662,Z2662⟩,⟨Z3546,Z7109,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7180 u16 16),(R u65 Z20 65)⟩,⟨Z1034,(R Z4795 u72 72),(R (R Z7847 u64 64) u128 128),Z1034⟩,⟨(R u104 Z1881 104),(R (R (R Z5341 u29 29) u90 90) u93 93),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2688 49),Z5859,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R Z7324 u16 16),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),(R Z4898 u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5486,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z6458,Z2841,Z2841⟩⟩,⟨⟨Z459,Z4214,Z7457,Z459⟩,⟨Z1371,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1371,Z1371⟩,⟨(R u109 Z2315 109),(R (R Z5660 u29 29) u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),(R (R Z6792 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4550 u29 29) u93 93),Z7628,(R u76 Z822 76)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5243 u90 90),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2524 49),(R (R Z5749 u29 29) u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6967,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z7207,(R u1 Z37 1)⟩,⟨Z1101,(R (R Z4830 u72 72) u90 90),Z1101,Z1101⟩,⟨(R Z1964 u40 40),(R (R Z5366 u29 29) u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2754,Z6044,Z2754,Z2754⟩⟩,⟨⟨Z263,Z3882,(R Z7345 u16 16),Z263⟩,⟨(R u23 Z1203 23),(R Z5069 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2213 43),(R (R (R Z5603 u29 29) u90 90) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u104 Z2878 104),Z6582,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u107 Z551 107),Z4292,(R (R Z7488 u64 64) u128 128),(R u107 Z551 107)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z5167 u78 78),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u45 Z2333 45),Z5687,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3099 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z908,Z4637,Z7660,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5261 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z5771,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,Z7007,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7246,(R u65 Z69 65)⟩,⟨Z1123,(R (R (R Z4850 u29 29) u72 72) u93 93),Z1123,Z1123⟩,⟨Z1988,Z5395,Z1988,Z1988⟩,⟨Z2777,(R Z6170 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u23 Z306 23),(R Z4040 u72 72),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u23 Z306 23)⟩,⟨Z1219,(R (R Z5089 u78 78) u90 90),Z1219,Z1219⟩,⟨(R u107 Z2235 107),(R Z5621 u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2959,(R (R Z6688 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u45 Z622 45),(R Z4451 u90 90),Z7543,(R u45 Z622 45)⟩,⟨Z1536,(R Z5190 u78 78),Z1536,Z1536⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5714 u29 29) u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3182 u64 64),(R Z6901 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z986,Z4716,Z7707,Z986⟩,⟨Z1779,Z5278,Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z5793,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,(R Z7055 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3816,(R Z7296 u16 16),Z139⟩,⟨Z1139,(R Z4867 u72 72),Z1139,Z1139⟩,⟨(R u104 Z2077 104),(R Z5441 u90 90),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u23 Z2807 23),Z6296,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z365,(R Z4160 u78 78),(R (R Z7422 u64 64) u128 128),Z365⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5122 u78 78) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2274 107),(R Z5643 u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2996 u90 90),(R (R Z6763 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4516 u29 29) u93 93),Z7583,(R Z748 u16 16)⟩,⟨Z1582,Z5212,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R (R Z5733 u29 29) u93 93),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3232 u64 64),(R Z6929 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1018,(R Z4769 u72 72),Z7789,Z1018⟩,⟨Z1853,Z5299,Z1853,Z1853⟩,⟨Z2667,Z5831,Z2667,Z2667⟩,⟨Z3564,Z7137,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,Z7188,(R u65 Z24 65)⟩,⟨(R Z1067 u29 29),(R (R Z4800 u72 72) u90 90),(R (R Z7852 u64 64) u128 128),(R Z1067 u29 29)⟩,⟨Z1890,(R Z5346 u90 90),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z5870,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R Z7330 u16 16),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),(R Z4902 u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2155,(R Z5588 u90 90),Z2155,Z2155⟩,⟨(R (R Z2861 u40 40) u64 64),Z6466,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4230,Z7463,(R Z483 u12 12)⟩,⟨(R u92 Z1387 92),(R Z5149 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2320 109),Z5665,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,Z6798,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4560,Z7635,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5247 u29 29) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z5753,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7218,(R u1 Z41 1)⟩,⟨Z1105,(R (R Z4835 u72 72) u90 90),Z1105,Z1105⟩,⟨(R Z1969 u40 40),(R (R Z5371 u29 29) u93 93),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2759,Z6068,Z2759,Z2759⟩⟩,⟨⟨Z270,Z3886,(R Z7362 u16 16),Z270⟩,⟨(R u23 Z1207 23),(R Z5076 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2221 43),(R (R (R Z5607 u29 29) u90 90) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2888 u128 128),(R (R Z6598 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4318 u90 90),Z7504,(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5171 u78 78),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u45 Z2337 45),Z5697,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3117 45),Z6856,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z931 u90 90),Z4673,Z7665,(R Z931 u90 90)⟩,⟨Z1731,(R (R Z5265 u29 29) u93 93),Z1731,Z1731⟩,⟨Z2575,Z5775,Z2575,Z2575⟩,⟨Z3451,(R (R Z7015 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R (R Z7264 u64 64) u128 128),Z88⟩,⟨Z1127,(R (R (R Z4854 u29 29) u72 72) u93 93),Z1127,Z1127⟩,⟨(R Z2017 u40 40),Z5408,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2781,Z6218,Z2781,Z2781⟩⟩,⟨⟨(R u23 Z320 23),(R Z4124 u78 78),Z7400,(R u23 Z320 23)⟩,⟨Z1238,(R Z5095 u78 78),Z1238,Z1238⟩,⟨(R u107 Z2241 107),(R Z5628 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2966,(R (R Z6708 u64 64) u128 128),Z2966,Z2966⟩⟩,⟨⟨(R u109 Z659 109),(R Z4460 u90 90),Z7559,(R u109 Z659 109)⟩,⟨Z1560,(R (R Z5197 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5720 u29 29) u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3193,Z6909,Z3193,Z3193⟩⟩,⟨⟨Z992,(R (R Z4753 u72 72) u78 78),(R (R Z7726 u64 64) u128 128),Z992⟩,⟨Z1784,Z5283,Z1784,Z1784⟩,⟨Z2646,Z5805,Z2646,Z2646⟩,⟨Z3495,(R Z7066 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3821,(R Z7302 u16 16),Z164⟩,⟨Z1143,(R Z4875 u72 72),Z1143,Z1143⟩,⟨(R u104 Z2083 104),(R (R Z5454 u29 29) u93 93),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2818,Z6316,Z2818,Z2818⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4170 u78 78),Z7429,(R (R Z378 u16 16) u40 40)⟩,⟨Z1312,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1312,Z1312⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5647 u90 90),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3005 43),(R Z6767 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z753,(R (R Z4528 u29 29) u93 93),Z7598,Z753⟩,⟨(R u23 Z1592 23),Z5216,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2511 113),(R (R Z5737 u29 29) u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z6934,Z3237,Z3237⟩⟩,⟨⟨Z1022,(R Z4774 u72 72),(R (R Z7795 u64 64) u128 128),Z1022⟩,⟨(R Z1862 u40 40),Z5304,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2671,Z5838,Z2671,Z2671⟩,⟨Z3613,(R (R Z7151 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7193,(R u65 Z28 65)⟩,⟨(R Z1093 u93 93),(R Z4805 u72 72),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1925 109),(R Z5350 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),Z5976,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7335 u16 16),(R u65 Z239 65)⟩,⟨(R u23 Z1164 23),(R (R Z5060 u78 78) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2178,(R Z5595 u90 90),Z2178,Z2178⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6490 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4246,(R (R Z7467 u64 64) u128 128),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1391 92),(R Z5153 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2324 109),Z5670,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3076 u28 28),(R (R Z6805 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,(R (R Z7642 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1656 92),Z5252,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2532 49),Z5763,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,(R (R Z6981 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7229,(R u1 Z45 1)⟩,⟨Z1109,(R Z4839 u72 72),Z1109,Z1109⟩,⟨Z1979,Z5375,Z1979,Z1979⟩,⟨Z2769,(R (R Z6100 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z292,(R (R Z4000 u72 72) u90 90),(R Z7368 u16 16),Z292⟩,⟨(R u23 Z1211 23),(R Z5080 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2225 43),(R Z5611 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4356,Z7517,(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5179 u78 78),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2357 109),Z5705,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3139 109),(R (R Z6862 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z936,Z4684,Z7678,Z936⟩,⟨Z1756,Z5269,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z5779,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z7031,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R (R Z7277 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1131,(R (R (R Z4858 u29 29) u72 72) u93 93),Z1131,Z1131⟩,⟨Z2022,Z5414,Z2022,Z2022⟩,⟨Z2785,(R Z6236 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z348 u72 72),(R Z4142 u78 78),Z7408,(R Z348 u72 72)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5100 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2245 43),(R Z5633 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z6715 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4470 u29 29) u93 93),Z7567,(R Z693 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5203,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5724 u29 29) u93 93),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3204,(R Z6918 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z999,(R (R Z4759 u72 72) u78 78),Z7772,Z999⟩,⟨(R u107 Z1819 107),Z5290,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,Z5814,Z2650,Z2650⟩,⟨Z3517,(R (R Z7081 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3828,(R Z7307 u16 16),(R u76 Z175 76)⟩,⟨Z1147,(R Z4885 u72 72),Z1147,Z1147⟩,⟨(R u104 Z2092 104),(R (R Z5459 u29 29) u93 93),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2830,(R (R Z6348 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z417 1),(R Z4178 u78 78),Z7435,(R u1 Z417 1)⟩,⟨Z1316,(R Z5137 u78 78),Z1316,Z1316⟩,⟨(R u45 Z2306 45),(R Z5652 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z772,(R (R Z4538 u29 29) u93 93),(R (R Z7604 u64 64) u128 128),Z772⟩,⟨Z1617,(R Z5235 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R (R Z5741 u29 29) u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3258 u128 128),Z6942,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u92 Z1026 92),(R Z4781 u72 72),Z7809,(R u92 Z1026 92)⟩,⟨(R u104 Z1869 104),Z5308,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2675,Z5842,Z2675,Z2675⟩,⟨Z3617,(R (R Z7171 u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7176 u16 16),(R u1 Z8 1)⟩,⟨Z1031,(R Z4789 u72 72),(R (R Z7829 u64 64) u128 128),Z1031⟩,⟨Z1877,(R (R Z5316 u29 29) u93 93),Z1877,Z1877⟩,⟨Z2680,Z5855,Z2680,Z2680⟩⟩,⟨⟨Z194,Z3854,(R Z7320 u16 16),Z194⟩,⟨(R u23 Z1153 23),(R Z4892 u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u104 (R Z2100 u72 72) 104),Z5477,(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,⟨(R Z2838 u87 87),Z6416,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4202 u90 90),(R (R Z7443 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1327,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R Z5657 u29 29) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),Z6785,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4544 u29 29) u93 93),Z7614,(R u76 Z809 76)⟩,⟨(R Z1623 u87 87),(R Z5240 u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2520 113),(R (R Z5746 u29 29) u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3321,Z6962,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R (R Z7201 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1098,(R (R (R (R Z4827 u29 29) u72 72) u90 90) u93 93),Z1098,Z1098⟩,⟨Z1949,Z5360,Z1949,Z1949⟩,⟨Z2748,Z6034,Z2748,Z2748⟩⟩,⟨⟨Z258,Z3879,(R Z7341 u16 16),Z258⟩,⟨(R u23 Z1173 23),(R Z5065 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2205,(R (R (R Z5600 u29 29) u90 90) u93 93),Z2205,Z2205⟩,⟨(R u104 Z2872 104),(R (R Z6530 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4270 u29 29) u93 93),(R (R Z7482 u64 64) u128 128),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1403,(R Z5163 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z5684,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u92 Z3093 92),(R (R Z6828 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z905,Z4628,Z7657,Z905⟩,⟨Z1665,(R (R Z5258 u29 29) u93 93),Z1665,Z1665⟩,⟨(R u113 Z2553 113),Z5768,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,Z7001,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R (R Z7237 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1114,(R Z4847 u72 72),Z1114,Z1114⟩,⟨(R u104 Z1984 104),Z5381,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2774,Z6140,Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),(R Z4020 u72 72),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1216,(R Z5085 u78 78),Z1216,Z1216⟩,⟨(R u107 Z2232 107),(R Z5616 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,Z6676,Z2947,Z2947⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4448 u90 90),Z7537,(R u92 (R u76 Z611 76) 92)⟩,⟨Z1532,(R Z5186 u78 78),Z1532,Z1532⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5711 u29 29) u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3179 u64 64),(R Z6885 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4704,(R (R Z7687 u64 64) u128 128),(R Z983 u87 87)⟩,⟨Z1775,Z5274,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z5784,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,Z7051,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z7293 u16 16),(R u65 Z127 65)⟩,⟨Z1136,(R Z4864 u72 72),Z1136,Z1136⟩,⟨Z2041,(R Z5438 u90 90),Z2041,Z2041⟩,⟨(R u23 Z2797 23),(R Z6266 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z354,(R Z4152 u78 78),Z7414,Z354⟩,⟨Z1254,(R (R Z5118 u78 78) u90 90),Z1254,Z1254⟩,⟨(R u107 Z2270 107),(R Z5639 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2993,(R (R Z6747 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z724,Z4510,Z7576,Z724⟩,⟨Z1579,(R Z5209 u90 90),Z1579,Z1579⟩,⟨(R u49 Z2495 49),(R (R Z5730 u29 29) u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3209,(R Z6925 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R Z1011 u28 28),(R (R Z4765 u72 72) u78 78),(R (R Z7781 u64 64) u128 128),(R Z1011 u28 28)⟩,⟨Z1837,Z5296,Z1837,Z1837⟩,⟨Z2663,Z5821,Z2663,Z2663⟩,⟨Z3547,Z7110,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7183 u16 16),(R u65 Z21 65)⟩,⟨(R u92 Z1035 92),(R Z4796 u72 72),(R (R Z7848 u64 64) u128 128),(R u92 Z1035 92)⟩,⟨(R u104 Z1882 104),(R Z5342 u90 90),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2694 49),Z5864,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R Z7325 u16 16),(R u1 Z206 1)⟩,⟨(R u23 Z1157 23),(R Z4899 u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5496,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,Z6460,Z2844,Z2844⟩⟩,⟨⟨Z469,Z4216,Z7458,Z469⟩,⟨(R Z1382 u28 28),(R (R (R Z5146 u29 29) u78 78) u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),(R (R Z5661 u29 29) u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),Z6794,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4552 u29 29) u93 93),(R (R Z7629 u64 64) u128 128),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5244 u90 90),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z5750 u29 29) u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,Z6969,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,Z7210,(R u1 Z38 1)⟩,⟨Z1102,(R (R Z4831 u72 72) u90 90),Z1102,Z1102⟩,⟨(R Z1965 u40 40),(R (R Z5367 u29 29) u93 93),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2755,Z6054,Z2755,Z2755⟩⟩,⟨⟨Z267,Z3883,(R Z7348 u16 16),Z267⟩,⟨(R u23 Z1204 23),(R Z5070 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2214 43),(R (R (R Z5604 u29 29) u90 90) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,Z6586,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z556 107),Z4294,(R (R Z7500 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R u92 Z1446 92),(R Z5168 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2334 45),Z5690,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z6851,Z3105,Z3105⟩⟩,⟨⟨Z921,Z4639,Z7662,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5262 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z5772,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,(R (R Z7008 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R (R Z7247 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1124,(R (R (R Z4851 u29 29) u72 72) u93 93),Z1124,Z1124⟩,⟨Z1989,Z5399,Z1989,Z1989⟩,⟨Z2778,Z6186,Z2778,Z2778⟩⟩,⟨⟨(R u23 Z308 23),(R Z4044 u72 72),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u23 Z308 23)⟩,⟨Z1220,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1220,Z1220⟩,⟨(R u107 Z2238 107),(R Z5623 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2961,Z6694,Z2961,Z2961⟩⟩,⟨⟨(R u45 Z625 45),(R Z4452 u90 90),Z7544,(R u45 Z625 45)⟩,⟨Z1537,(R Z5192 u78 78),Z1537,Z1537⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5715 u29 29) u93 93),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3184 u64 64),Z6904,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4724,Z7710,(R Z988 u87 87)⟩,⟨Z1780,Z5279,Z1780,Z1780⟩,⟨Z2626,Z5799,Z2626,Z2626⟩,⟨Z3489,(R Z7056 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R Z7298 u16 16),Z141⟩,⟨Z1140,(R Z4872 u72 72),Z1140,Z1140⟩,⟨(R u104 Z2078 104),(R (R Z5443 u29 29) u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2808,Z6300,Z2808,Z2808⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4162 u78 78),Z7423,(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5124 u78 78) u90 90),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5644 u90 90),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z2997 u90 90),(R Z6764 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4520 u29 29) u93 93),Z7584,(R Z749 u16 16)⟩,⟨(R u23 Z1589 23),Z5213,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2508 113),(R (R Z5734 u29 29) u93 93),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3234 u64 64),(R Z6930 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1019,(R (R Z4771 u72 72) u90 90),(R (R Z7790 u64 64) u128 128),Z1019⟩,⟨(R Z1858 u40 40),Z5300,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2668,Z5834,Z2668,Z2668⟩,⟨Z3572,Z7140,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7189,(R u65 Z25 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4801 u72 72),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),(R Z5347 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z5871,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),(R Z4903 u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2175,(R Z5590 u90 90),Z2175,Z2175⟩,⟨(R Z2862 u64 64),Z6476,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z485 u12 12),Z4232,Z7464,(R Z485 u12 12)⟩,⟨(R u92 Z1388 92),(R Z5150 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2321 109),Z5666,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),Z6801,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,Z7638,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5248,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z5758,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7223,(R u1 Z42 1)⟩,⟨Z1106,(R (R Z4836 u72 72) u90 90),Z1106,Z1106⟩,⟨(R u104 Z1970 104),(R (R Z5372 u29 29) u93 93),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2760,Z6086,Z2760,Z2760⟩⟩,⟨⟨Z272,(R (R Z3980 u72 72) u78 78),(R Z7363 u16 16),Z272⟩,⟨(R u23 Z1208 23),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2222 43),(R Z5608 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R (R Z6599 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4326 u29 29) u93 93),Z7507,(R u92 (R u76 Z597 76) 92)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z5173 u78 78),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2338 45),Z5699,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3119 45),Z6858,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z932,Z4675,(R (R Z7666 u64 64) u128 128),Z932⟩,⟨Z1742,(R (R Z5266 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z5776,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,Z7018,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7267,(R u1 Z89 1)⟩,⟨Z1128,(R (R (R Z4855 u29 29) u72 72) u93 93),Z1128,Z1128⟩,⟨(R Z2018 u40 40),Z5410,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2782,(R (R Z6230 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z341,(R Z4126 u78 78),Z7402,Z341⟩,⟨Z1240,(R Z5097 u78 78),Z1240,Z1240⟩,⟨Z2242,(R Z5629 u90 90),Z2242,Z2242⟩,⟨Z2971,(R (R Z6710 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4462 u90 90),(R (R Z7560 u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5198,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨Z2435,(R (R Z5721 u29 29) u93 93),Z2435,Z2435⟩,⟨Z3201,Z6913,Z3201,Z3201⟩⟩,⟨⟨Z993,(R (R Z4756 u72 72) u78 78),(R (R Z7729 u64 64) u128 128),Z993⟩,⟨(R u43 Z1789 43),Z5284,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,Z5807,Z2647,Z2647⟩,⟨Z3496,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3823,(R Z7303 u16 16),(R Z165 u12 12)⟩,⟨Z1144,(R Z4878 u72 72),Z1144,Z1144⟩,⟨(R u104 Z2086 104),(R (R Z5455 u29 29) u93 93),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2819,Z6320,Z2819,Z2819⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4172 u78 78),Z7430,(R (R Z379 u16 16) u40 40)⟩,⟨Z1313,(R Z5128 u78 78),Z1313,Z1313⟩,⟨(R u45 Z2299 45),(R Z5648 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z6770 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z756,(R (R Z4532 u29 29) u93 93),Z7601,Z756⟩,⟨Z1604,Z5218,Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R (R Z5738 u29 29) u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3250,Z6935,Z3250,Z3250⟩⟩,⟨⟨(R u92 Z1023 92),(R Z4775 u72 72),(R (R Z7796 u64 64) u128 128),(R u92 Z1023 92)⟩,⟨(R Z1863 u40 40),Z5305,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2672,Z5839,Z2672,Z2672⟩,⟨Z3614,Z7156,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,Z7194,(R u65 Z29 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4806 u72 72),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),(R Z5351 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),Z5984,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z244,Z3875,(R Z7336 u16 16),Z244⟩,⟨(R u23 Z1165 23),(R Z5061 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2201,(R Z5596 u90 90),Z2201,Z2201⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6492 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4248,(R (R Z7473 u64 64) u128 128),(R u43 Z525 43)⟩,⟨(R u92 Z1392 92),(R Z5154 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2325 109),Z5671,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6810,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4580,Z7652,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1657 92),Z5253,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2549 113),Z5764,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7230,(R u65 Z62 65)⟩,⟨Z1110,(R Z4840 u72 72),Z1110,Z1110⟩,⟨(R u104 Z1980 104),Z5376,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2770,Z6102,Z2770,Z2770⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4002 u72 72),(R (R (R Z7369 u16 16) u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1212,(R Z5081 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2226 107),(R Z5612 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4364,(R (R Z7521 u64 64) u128 128),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 (R Z1461 u90 90) 92),(R Z5180 u78 78),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u109 Z2358 109),Z5707,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3143 109),Z6875,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u23 Z941 23),Z4688,(R (R Z7681 u64 64) u128 128),(R u23 Z941 23)⟩,⟨Z1768,Z5270,Z1768,Z1768⟩,⟨(R u113 Z2603 113),Z5780,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7032,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7286 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1132,(R Z4859 u72 72),Z1132,Z1132⟩,⟨(R u104 Z2025 104),(R (R (R Z5432 u29 29) u90 90) u93 93),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2786,(R Z6244 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4144 u78 78),Z7409,(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5101 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2247 43),(R Z5634 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,(R (R Z6730 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4472 u29 29) u93 93),Z7569,(R Z694 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5204,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5726 u29 29) u93 93),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3205 u128 128),(R Z6919 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1001,(R (R Z4760 u72 72) u78 78),Z7773,Z1001⟩,⟨(R u107 Z1827 107),Z5291,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z5815,Z2651,Z2651⟩,⟨Z3536,Z7086,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3829,(R Z7308 u16 16),(R u76 Z176 76)⟩,⟨(R u23 Z1149 23),(R Z4886 u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u104 Z2096 104),(R (R Z5460 u29 29) u93 93),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2834,Z6356,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z420 1),(R Z4180 u78 78),Z7436,(R u1 Z420 1)⟩,⟨Z1317,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1317,Z1317⟩,⟨(R u45 Z2308 45),(R (R Z5653 u29 29) u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3028 107),Z6779,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z773,(R (R Z4540 u29 29) u93 93),Z7605,Z773⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z5236 u29 29) u90 90) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R (R Z5742 u29 29) u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),Z6944,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1027,(R Z4782 u72 72),(R (R Z7811 u64 64) u128 128),Z1027⟩,⟨(R u104 Z1870 104),Z5309,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2676,Z5850,Z2676,Z2676⟩,⟨Z3618,(R (R Z7172 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7177 u16 16),(R u1 Z18 1)⟩,⟨(R u92 Z1032 92),(R Z4791 u72 72),(R (R Z7831 u64 64) u128 128),(R u92 Z1032 92)⟩,⟨Z1879,Z5324,Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z5857,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R Z7321 u16 16),(R u1 Z195 1)⟩,⟨(R u23 Z1154 23),(R Z4894 u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u104 (R Z2101 u72 72) 104),Z5478,(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,⟨(R Z2839 u87 87),(R (R Z6446 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,Z7453,(R u65 Z449 65)⟩,⟨(R Z1333 u28 28),(R (R (R Z5143 u29 29) u78 78) u93 93),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z5658 u29 29) u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),Z6788,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4546 u29 29) u93 93),(R (R Z7617 u64 64) u128 128),(R u76 Z810 76)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5241 u90 90),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2521 113),(R (R Z5747 u29 29) u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z7203,Z35⟩,⟨Z1099,(R (R Z4828 u72 72) u90 90),Z1099,Z1099⟩,⟨Z1953,Z5362,Z1953,Z1953⟩,⟨Z2749,(R Z6038 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z261,Z3880,(R (R (R Z7342 u16 16) u64 64) u128 128),Z261⟩,⟨Z1201,(R Z5066 u78 78),Z1201,Z1201⟩,⟨Z2206,(R (R (R Z5601 u29 29) u90 90) u93 93),Z2206,Z2206⟩,⟨Z2873,(R (R Z6532 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4272 u29 29) u93 93),(R (R Z7485 u64 64) u128 128),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1412,(R Z5164 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z5685,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u92 Z3094 92),Z6831,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z906,Z4632,Z7658,Z906⟩,⟨(R u92 Z1668 92),(R (R Z5259 u29 29) u93 93),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2554 113),Z5769,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z7002,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7239,(R u65 Z67 65)⟩,⟨Z1115,(R Z4848 u72 72),Z1115,Z1115⟩,⟨(R u104 Z1985 104),Z5384,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2775,Z6162,Z2775,Z2775⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4036 u72 72),(R Z7389 u16 16),(R (R Z299 u72 72) u78 78)⟩,⟨Z1217,(R Z5086 u78 78),Z1217,Z1217⟩,⟨(R u107 Z2233 107),(R Z5617 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2950,Z6682,Z2950,Z2950⟩⟩,⟨⟨(R u76 Z613 76),(R Z4449 u90 90),(R (R Z7538 u64 64) u128 128),(R u76 Z613 76)⟩,⟨Z1533,(R Z5187 u78 78),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5712 u29 29) u93 93),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3180 u64 64),Z6894,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4706,Z7703,(R Z984 u87 87)⟩,⟨Z1777,Z5275,Z1777,Z1777⟩,⟨(R u113 Z2614 113),Z5786,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R (R Z7052 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7294 u16 16),(R u65 Z128 65)⟩,⟨Z1137,(R Z4865 u72 72),Z1137,Z1137⟩,⟨Z2048,(R Z5439 u90 90),Z2048,Z2048⟩,⟨(R u23 Z2802 23),(R Z6286 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z356,(R Z4156 u78 78),Z7415,Z356⟩,⟨Z1278,(R (R Z5119 u78 78) u90 90),Z1278,Z1278⟩,⟨(R u107 Z2271 107),(R Z5641 u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2994 u90 90),Z6749,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z746 u16 16),Z4512,(R (R Z7577 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u23 Z1580 23),Z5210,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2505 49),(R (R Z5731 u29 29) u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3210 u128 128),(R Z6927 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1016,(R (R Z4766 u72 72) u78 78),Z7787,Z1016⟩,⟨Z1841,Z5297,Z1841,Z1841⟩,⟨Z2664,Z5825,Z2664,Z2664⟩,⟨Z3553,(R (R Z7117 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R Z7186 u16 16),(R u65 Z22 65)⟩,⟨Z1038,(R Z4797 u72 72),(R (R Z7850 u64 64) u128 128),Z1038⟩,⟨Z1883,(R Z5344 u90 90),Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z5866,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3862,(R Z7327 u16 16),(R u65 Z221 65)⟩,⟨(R u23 Z1158 23),(R Z4900 u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5503,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,Z6462,Z2847,Z2847⟩⟩,⟨⟨Z476,Z4222,Z7459,Z476⟩,⟨(R Z1383 u28 28),(R (R (R Z5147 u29 29) u78 78) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),(R (R Z5662 u29 29) u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z6795,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R (R Z7631 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5245 u90 90),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z5751 u29 29) u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R (R Z6970 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R (R Z7214 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z4833 u72 72) u90 90),Z1103,Z1103⟩,⟨(R Z1966 u40 40),(R (R Z5368 u29 29) u93 93),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2756,Z6056,Z2756,Z2756⟩⟩,⟨⟨Z268,Z3884,(R Z7351 u16 16),Z268⟩,⟨(R u23 Z1205 23),(R Z5072 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2216 43),(R (R (R Z5605 u29 29) u90 90) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2882 104),Z6594,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u107 Z557 107),Z4296,Z7501,(R u107 Z557 107)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z5169 u78 78),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 Z2335 45),Z5691,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),Z6854,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z922,Z4644,Z7663,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5263 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z5773,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,Z7012,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7261,(R u65 Z71 65)⟩,⟨Z1125,(R (R (R Z4852 u29 29) u72 72) u93 93),Z1125,Z1125⟩,⟨Z1994,Z5402,Z1994,Z1994⟩,⟨Z2779,Z6198,Z2779,Z2779⟩⟩,⟨⟨Z309,(R Z4048 u72 72),(R (R (R Z7397 u16 16) u64 64) u128 128),Z309⟩,⟨Z1221,(R Z5093 u78 78),Z1221,Z1221⟩,⟨(R u107 Z2239 107),(R Z5625 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2962,(R (R Z6698 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z639 u29 29),(R Z4454 u90 90),(R (R Z7545 u64 64) u128 128),(R Z639 u29 29)⟩,⟨Z1538,(R Z5195 u90 90),Z1538,Z1538⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5716 u29 29) u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3189,Z6905,Z3189,Z3189⟩⟩,⟨⟨Z989,(R (R Z4751 u72 72) u78 78),(R (R Z7711 u64 64) u128 128),Z989⟩,⟨Z1781,Z5281,Z1781,Z1781⟩,⟨Z2628,Z5801,Z2628,Z2628⟩,⟨Z3491,(R Z7059 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3818,(R Z7299 u16 16),Z160⟩,⟨Z1141,(R Z4873 u72 72),Z1141,Z1141⟩,⟨(R u104 Z2080 104),Z5447,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2815,Z6302,Z2815,Z2815⟩⟩,⟨⟨(R Z376 u40 40),(R Z4166 u78 78),Z7425,(R Z376 u40 40)⟩,⟨(R Z1304 u90 90),(R (R Z5125 u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2276 107),(R Z5645 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2998 u90 90),(R Z6765 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z750,(R (R Z4522 u29 29) u93 93),(R (R Z7587 u64 64) u128 128),Z750⟩,⟨(R u23 Z1590 23),Z5214,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2509 113),(R (R Z5735 u29 29) u93 93),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z1020 92),(R Z4772 u72 72),Z7792,(R u92 Z1020 92)⟩,⟨(R Z1859 u40 40),Z5301,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2669,Z5835,Z2669,Z2669⟩,⟨Z3575,Z7142,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,Z7190,(R u65 Z26 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z4802 u29 29) u72 72) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1918 109),(R Z5348 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z5872,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7332 u16 16),(R u65 Z232 65)⟩,⟨(R u23 Z1162 23),(R Z5057 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2176,(R Z5592 u90 90),Z2176,Z2176⟩,⟨(R Z2863 u40 40),Z6478,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u76 Z489 76),Z4238,Z7465,(R u76 Z489 76)⟩,⟨(R u92 Z1389 92),(R Z5151 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2322 109),Z5667,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6803,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4570,Z7639,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1652 92),Z5249,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2530 49),Z5759,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,Z6978,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R (R Z7226 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1107,(R (R Z4837 u72 72) u90 90),Z1107,Z1107⟩,⟨(R u104 Z1972 104),Z5373,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2762,Z6094,Z2762,Z2762⟩⟩,⟨⟨Z273,(R Z3982 u72 72),(R Z7366 u16 16),Z273⟩,⟨(R u23 Z1209 23),(R Z5078 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2223 43),(R Z5609 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4328 u29 29) u93 93),(R (R Z7511 u64 64) u128 128),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 Z1457 92),(R Z5177 u78 78),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2339 45),Z5700,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3134 109),Z6860,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z933 u90 90),Z4676,Z7669,(R Z933 u90 90)⟩,⟨Z1754,(R (R Z5267 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z5777,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,(R (R Z7021 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7270,(R u1 Z91 1)⟩,⟨Z1129,(R (R (R Z4856 u29 29) u72 72) u93 93),Z1129,Z1129⟩,⟨(R Z2020 u40 40),Z5411,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2783,(R (R Z6232 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z344,(R Z4132 u78 78),Z7403,Z344⟩,⟨Z1242,(R Z5098 u78 78),Z1242,Z1242⟩,⟨(R u43 Z2243 43),(R Z5630 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,(R (R Z6712 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z688,(R Z4464 u90 90),(R (R Z7563 u64 64) u128 128),Z688⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z5199,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5722 u29 29) u93 93),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3202,(R (R Z6916 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z995,(R (R (R (R Z4757 u29 29) u72 72) u78 78) u93 93),(R (R Z7731 u64 64) u128 128),Z995⟩,⟨(R u107 Z1815 107),Z5288,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,Z5811,Z2648,Z2648⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3826,(R Z7305 u16 16),(R Z166 u12 12)⟩,⟨Z1145,(R Z4880 u72 72),Z1145,Z1145⟩,⟨(R u104 Z2087 104),(R (R Z5456 u29 29) u93 93),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2821,Z6332,Z2821,Z2821⟩⟩,⟨⟨Z406,(R Z4174 u78 78),Z7432,Z406⟩,⟨Z1314,(R Z5132 u78 78),Z1314,Z1314⟩,⟨(R u45 Z2300 45),(R Z5649 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R Z6771 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z758,(R (R Z4534 u29 29) u93 93),Z7602,Z758⟩,⟨Z1605,Z5219,Z1605,Z1605⟩,⟨(R u113 Z2513 113),(R (R Z5739 u29 29) u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3252,Z6937,Z3252,Z3252⟩⟩,⟨⟨(R u92 Z1024 92),(R Z4777 u72 72),Z7800,(R u92 Z1024 92)⟩,⟨(R u104 Z1864 104),Z5306,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2673,Z5840,Z2673,Z2673⟩,⟨Z3615,(R (R Z7166 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,Z7197,(R u65 Z30 65)⟩,⟨Z1095,(R Z4809 u72 72),Z1095,Z1095⟩,⟨(R u109 Z1936 109),(R (R Z5352 u29 29) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),Z6022,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z247,Z3876,(R Z7338 u16 16),Z247⟩,⟨(R u23 Z1166 23),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2202,(R Z5597 u90 90),Z2202,Z2202⟩,⟨Z2867,Z6498,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z530 43),Z4250,Z7479,(R u43 Z530 43)⟩,⟨(R u92 Z1393 92),(R Z5156 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2327 109),Z5673,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6820,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z4584,Z7653,Z883⟩,⟨Z1659,Z5255,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z5765,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3380,Z6984,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7233,(R u65 Z63 65)⟩,⟨Z1111,(R Z4842 u72 72),Z1111,Z1111⟩,⟨(R u104 Z1981 104),Z5377,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2771,Z6110,Z2771,Z2771⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4004 u72 72),(R Z7373 u16 16),(R (R Z295 u72 72) u78 78)⟩,⟨Z1213,(R Z5082 u78 78),Z1213,Z1213⟩,⟨(R u107 Z2228 107),(R Z5613 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z6646,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z4426 u29 29) u90 90) u93 93),Z7531,(R u92 (R u76 Z607 76) 92)⟩,⟨Z1519,(R Z5181 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2360 109),(R (R Z5708 u29 29) u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R (R Z6877 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z960,Z4700,Z7683,Z960⟩,⟨Z1771,Z5271,Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z5781,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,(R (R Z7033 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R (R Z7289 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1133,(R Z4860 u72 72),Z1133,Z1133⟩,⟨(R u104 Z2028 104),(R Z5435 u90 90),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2787,(R Z6248 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z4146 u29 29) u78 78) u93 93),(R (R Z7410 u64 64) u128 128),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5115 u78 78) u90 90),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2248 43),(R Z5635 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,(R Z6732 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R Z695 u16 16),Z4476,Z7570,(R Z695 u16 16)⟩,⟨Z1572,Z5205,Z1572,Z1572⟩,⟨(R u104 Z2476 104),(R (R Z5727 u29 29) u93 93),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3206 u128 128),(R Z6920 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1002,(R (R Z4761 u72 72) u78 78),(R (R Z7775 u64 64) u128 128),Z1002⟩,⟨(R u107 Z1828 107),Z5292,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,Z5816,Z2652,Z2652⟩,⟨Z3540,Z7087,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3830,(R Z7309 u16 16),(R u76 Z182 76)⟩,⟨(R u23 Z1150 23),(R Z4887 u72 72),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u104 (R Z2097 u72 72) 104),(R (R Z5461 u29 29) u93 93),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R Z2835 u87 87),Z6384,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u78 78),Z7439,(R u65 Z437 65)⟩,⟨Z1324,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1324,Z1324⟩,⟨(R u45 Z2309 45),(R (R Z5654 u29 29) u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3031 107),Z6781,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z774,(R (R Z4541 u29 29) u93 93),Z7607,Z774⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5237 u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),(R (R Z5743 u29 29) u93 93),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1028,(R Z4783 u72 72),(R (R Z7814 u64 64) u128 128),Z1028⟩,⟨Z1873,Z5310,Z1873,Z1873⟩,⟨Z2677,Z5851,Z2677,Z2677⟩,⟨Z3619,(R Z7173 u16 16),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7179 u16 16),(R u65 Z19 65)⟩,⟨(R u92 Z1033 92),(R Z4794 u72 72),(R (R Z7845 u64 64) u128 128),(R u92 Z1033 92)⟩,⟨(R u104 Z1880 104),(R Z5340 u90 90),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2687 49),Z5858,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3859,(R Z7323 u16 16),(R u1 Z199 1)⟩,⟨(R u23 Z1155 23),(R Z4895 u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5481,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R Z6448 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z455,(R (R Z4212 u29 29) u93 93),Z7456,Z455⟩,⟨Z1360,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R (R Z5659 u29 29) u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),Z6790,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z813,(R (R Z4548 u29 29) u93 93),(R (R Z7626 u64 64) u128 128),Z813⟩,⟨Z1625,(R Z5242 u90 90),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R (R Z5748 u29 29) u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,Z7204,(R u1 Z36 1)⟩,⟨Z1100,(R (R Z4829 u72 72) u90 90),Z1100,Z1100⟩,⟨Z1962,(R (R Z5363 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2750,(R Z6040 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z262,Z3881,(R Z7344 u16 16),Z262⟩,⟨(R u23 Z1202 23),(R Z5067 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2212 43),(R (R (R Z5602 u29 29) u90 90) u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2876 104),Z6572,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4274,(R (R Z7487 u64 64) u128 128),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 Z1444 92),(R Z5166 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2332 45),Z5686,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u92 Z3098 92),Z6834,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z907,Z4636,(R (R Z7659 u64 64) u128 128),Z907⟩,⟨(R Z1675 u128 128),(R (R Z5260 u29 29) u93 93),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2555 113),Z5770,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,Z7005,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7240,(R u65 Z68 65)⟩,⟨Z1122,(R (R (R Z4849 u29 29) u72 72) u93 93),Z1122,Z1122⟩,⟨Z1987,Z5385,Z1987,Z1987⟩,⟨Z2776,(R (R Z6166 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z300,(R Z4038 u72 72),(R (R (R Z7391 u16 16) u64 64) u128 128),Z300⟩,⟨Z1218,(R Z5087 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2234 107),(R Z5619 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R (R Z6686 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z618,(R Z4450 u90 90),Z7541,Z618⟩,⟨Z1535,(R Z5189 u78 78),Z1535,Z1535⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5713 u29 29) u93 93),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3181 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4712,(R (R Z7704 u64 64) u128 128),(R Z985 u87 87)⟩,⟨Z1778,Z5276,Z1778,Z1778⟩,⟨(R u113 Z2616 113),Z5788,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R Z7053 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7295 u16 16),(R u65 Z130 65)⟩,⟨Z1138,(R Z4866 u72 72),Z1138,Z1138⟩,⟨(R u104 Z2076 104),(R Z5440 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u23 Z2805 23),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z359,(R Z4158 u78 78),Z7419,Z359⟩,⟨(R Z1279 u29 29),(R (R Z5120 u78 78) u90 90),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5642 u90 90),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z2995 u90 90),Z6756,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4514 u29 29) u93 93),Z7579,(R Z747 u16 16)⟩,⟨(R u23 Z1581 23),(R (R Z5211 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),(R (R Z5732 u29 29) u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R Z6928 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z4767 u72 72) u78 78),Z7788,(R u92 Z1017 92)⟩,⟨Z1847,Z5298,Z1847,Z1847⟩,⟨Z2665,Z5830,Z2665,Z2665⟩,⟨Z3561,(R (R Z7127 u64 64) u128 128),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1042,(R Z4798 u72 72),(R (R Z7851 u64 64) u128 128),Z1042⟩,⟨Z1887,(R Z5345 u90 90),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z5869,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R Z7328 u16 16),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),(R Z4901 u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5587 u29 29) u90 90) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6464,Z2853,Z2853⟩⟩,⟨⟨Z478,Z4224,(R (R Z7460 u64 64) u128 128),Z478⟩,⟨(R Z1385 u28 28),(R Z5148 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),Z5664,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,Z6797,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4558,(R (R Z7632 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5246 u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z5752 u29 29) u93 93),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7215,(R u1 Z40 1)⟩,⟨Z1104,(R (R Z4834 u72 72) u90 90),Z1104,Z1104⟩,⟨(R Z1967 u40 40),(R (R Z5370 u29 29) u93 93),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2757,Z6058,Z2757,Z2757⟩⟩,⟨⟨Z269,Z3885,(R (R (R Z7352 u16 16) u64 64) u128 128),Z269⟩,⟨(R u23 Z1206 23),(R (R Z5075 u78 78) u90 90),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2217 43),(R (R (R Z5606 u29 29) u90 90) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u104 Z2885 104),(R (R Z6597 u64 64) u128 128),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u76 Z592 76),Z4300,Z7503,(R u76 Z592 76)⟩,⟨(R u92 Z1448 92),(R Z5170 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2336 45),Z5693,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3113 45),(R (R Z6855 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z930 u90 90),Z4654,Z7664,(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5264 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,Z5774,Z2574,Z2574⟩,⟨Z3447,Z7014,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z87,Z3764,Z7263,Z87⟩,⟨Z1126,(R (R (R Z4853 u29 29) u72 72) u93 93),Z1126,Z1126⟩,⟨Z1996,Z5403,Z1996,Z1996⟩,⟨Z2780,Z6206,Z2780,Z2780⟩⟩,⟨⟨(R u23 Z310 23),(R Z4122 u78 78),Z7399,(R u23 Z310 23)⟩,⟨Z1227,(R Z5094 u78 78),Z1227,Z1227⟩,⟨(R u107 Z2240 107),(R Z5627 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2965,(R (R Z6700 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),(R Z4458 u90 90),Z7558,(R u109 Z657 109)⟩,⟨Z1539,Z5196,Z1539,Z1539⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5719 u29 29) u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3191,Z6908,Z3191,Z3191⟩⟩,⟨⟨Z990,(R (R Z4752 u72 72) u78 78),(R (R Z7717 u64 64) u128 128),Z990⟩,⟨Z1782,Z5282,Z1782,Z1782⟩,⟨Z2645,Z5804,Z2645,Z2645⟩,⟨Z3493,(R Z7060 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3820,(R Z7300 u16 16),(R Z162 u12 12)⟩,⟨Z1142,(R Z4874 u72 72),Z1142,Z1142⟩,⟨(R u104 Z2081 104),Z5453,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2816,Z6304,Z2816,Z2816⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4168 u78 78),Z7426,(R (R Z377 u16 16) u40 40)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5126 u78 78) u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5646 u90 90),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2999,(R Z6766 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z752,(R (R Z4524 u29 29) u93 93),Z7597,Z752⟩,⟨Z1591,Z5215,Z1591,Z1591⟩,⟨(R u113 Z2510 113),(R (R Z5736 u29 29) u93 93),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3236 u64 64),Z6933,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1021,(R (R (R Z4773 u29 29) u72 72) u93 93),(R (R Z7793 u64 64) u128 128),Z1021⟩,⟨(R Z1860 u40 40),Z5302,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2670,Z5836,Z2670,Z2670⟩,⟨Z3578,(R (R Z7144 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,Z7191,(R u65 Z27 65)⟩,⟨(R Z1091 u87 87),(R Z4804 u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5349 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z5972,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R Z7334 u16 16),(R u65 Z237 65)⟩,⟨(R u23 Z1163 23),(R Z5058 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2177,(R Z5593 u90 90),Z2177,Z2177⟩,⟨(R (R Z2864 u40 40) u64 64),Z6486,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4240,Z7466,(R u76 Z500 76)⟩,⟨(R u92 Z1390 92),(R Z5152 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2323 109),Z5669,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6804,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4572,Z7641,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1653,Z5250,Z1653,Z1653⟩,⟨(R u49 Z2531 49),Z5761,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3373,Z6980,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7227,(R u1 Z44 1)⟩,⟨Z1108,(R (R (R Z4838 u29 29) u72 72) u93 93),Z1108,Z1108⟩,⟨Z1976,Z5374,Z1976,Z1976⟩,⟨Z2768,(R (R Z6098 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z283,(R (R Z3998 u72 72) u90 90),(R Z7367 u16 16),Z283⟩,⟨(R u23 Z1210 23),(R Z5079 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2224 43),(R Z5610 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),Z6612,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4340,Z7513,(R u76 Z602 76)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z5178 u78 78),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2356 109),Z5701,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3137 109),Z6861,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z934 u90 90),Z4680,(R (R Z7672 u64 64) u128 128),(R Z934 u90 90)⟩,⟨Z1755,Z5268,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z5778,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R (R Z7030 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R (R Z7271 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1130,(R (R (R Z4857 u29 29) u72 72) u93 93),Z1130,Z1130⟩,⟨(R Z2021 u40 40),Z5412,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2784,(R Z6234 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4140 u78 78) u90 90),Z7406,(R (R Z347 u72 72) u87 87)⟩,⟨Z1245,(R Z5099 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2244 43),(R Z5631 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,Z6713,Z2975,Z2975⟩⟩,⟨⟨(R Z692 u16 16),(R Z4466 u90 90),(R (R Z7566 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5202,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5723 u29 29) u93 93),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3203,(R Z6917 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z996,(R (R Z4758 u72 72) u78 78),(R (R Z7732 u64 64) u128 128),Z996⟩,⟨(R u107 Z1818 107),Z5289,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,Z5813,Z2649,Z2649⟩,⟨Z3512,Z7074,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3827,(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1146,(R Z4881 u72 72),Z1146,Z1146⟩,⟨(R u104 Z2089 104),(R (R Z5458 u29 29) u93 93),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2827,(R (R Z6346 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R Z4176 u78 78),(R (R Z7433 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1315,(R Z5136 u78 78),Z1315,Z1315⟩,⟨(R u45 Z2301 45),(R Z5650 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),(R Z6774 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z764,(R (R Z4536 u29 29) u93 93),Z7603,Z764⟩,⟨Z1608,Z5221,Z1608,Z1608⟩,⟨(R u113 Z2514 113),(R (R Z5740 u29 29) u93 93),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3255,Z6938,Z3255,Z3255⟩⟩,⟨⟨Z1025,(R Z4780 u72 72),(R (R Z7802 u64 64) u128 128),Z1025⟩,⟨Z1866,Z5307,Z1866,Z1866⟩,⟨Z2674,Z5841,Z2674,Z2674⟩,⟨Z3616,(R (R Z7169 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,Z7198,(R u65 Z31 65)⟩,⟨Z1096,(R Z4811 u72 72),Z1096,Z1096⟩,⟨Z1939,Z5353,Z1939,Z1939⟩,⟨Z2731,(R (R Z6026 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z249,Z3877,(R Z7339 u16 16),Z249⟩,⟨(R u23 Z1167 23),(R Z5063 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2203,(R (R (R Z5598 u29 29) u90 90) u93 93),Z2203,Z2203⟩,⟨(R u104 Z2869 104),Z6506,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u43 Z531 43),Z4252,Z7480,(R u43 Z531 43)⟩,⟨(R u92 Z1394 92),(R Z5159 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2328 109),Z5678,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3082 92),Z6821,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z894,Z4588,Z7655,Z894⟩,⟨(R u92 Z1662 92),Z5256,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2551 113),Z5766,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,Z6988,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7234,(R u65 Z64 65)⟩,⟨Z1112,(R Z4844 u72 72),Z1112,Z1112⟩,⟨(R u104 Z1982 104),Z5378,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2772,Z6126,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4008 u29 29) u72 72) u93 93),(R Z7375 u16 16),(R Z296 u72 72)⟩,⟨Z1214,(R Z5083 u78 78),Z1214,Z1214⟩,⟨(R u107 Z2229 107),(R Z5614 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R (R Z6650 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R (R Z4428 u29 29) u90 90) u93 93),Z7534,(R u92 (R u76 Z608 76) 92)⟩,⟨Z1530,(R Z5183 u78 78),Z1530,Z1530⟩,⟨(R u109 Z2361 109),(R (R Z5709 u29 29) u93 93),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R (R Z6880 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z971,Z4701,(R (R Z7684 u64 64) u128 128),Z971⟩,⟨Z1772,Z5272,Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z5782,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R (R Z7035 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R (R Z7291 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1134,(R Z4861 u72 72),Z1134,Z1134⟩,⟨(R u104 Z2029 104),(R Z5436 u90 90),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2795,(R Z6250 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z4148 u29 29) u78 78) u93 93),Z7411,(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2250 43),(R Z5636 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,Z6740,Z2986,Z2986⟩⟩,⟨⟨Z696,Z4506,Z7571,Z696⟩,⟨(R u23 Z1577 23),Z5206,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2484 u128 128),(R (R Z5728 u29 29) u93 93),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3207 u128 128),(R Z6923 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1005,(R (R Z4763 u72 72) u78 78),Z7777,Z1005⟩,⟨(R u107 Z1830 107),Z5294,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2659,Z5819,Z2659,Z2659⟩,⟨Z3542,Z7093,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3831,(R Z7312 u16 16),(R u76 Z187 76)⟩,⟨(R u23 Z1151 23),(R Z4888 u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u104 (R Z2098 u72 72) 104),(R (R Z5462 u29 29) u93 93),(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨(R Z2836 u87 87),(R (R Z6400 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4188 u78 78),Z7440,(R u65 Z440 65)⟩,⟨Z1325,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1325,Z1325⟩,⟨(R u45 Z2310 45),(R (R Z5655 u29 29) u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),Z6782,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z775,(R (R Z4542 u29 29) u93 93),Z7608,Z775⟩,⟨(R Z1621 u93 93),(R Z5238 u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2518 113),(R (R Z5744 u29 29) u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3262 u128 128),Z6959,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u92 Z1029 92),(R (R Z4786 u72 72) u90 90),(R (R Z7816 u64 64) u128 128),(R u92 Z1029 92)⟩,⟨(R u104 Z1875 104),Z5311,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2678,Z5853,Z2678,Z2678⟩,⟨Z3620,(R Z7174 u16 16),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38607 ok38607)
