import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26697 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199997) (lf 3589) (lf 3589)) (node (lf 23533541003) (lf 25817546806) (lf 23533541003) (lf 23533541003)) (node (lf 53843595) (lf 14521858541582) (lf 53843595) (lf 53843595)) (node (lf 25028547102796) (lf 14312731074574) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 13763258682500) (lf 211321) (lf 13763258682500) (lf 13763258682500)) (node (lf 20899323730984) (lf 25186334) (lf 20899323730984) (lf 20899323730984)) (node (lf 16520780028104) (lf 15972892725286) (lf 16520780028104) (lf 16520780028104)) (node (lf 8813030826419378) (lf 16379155080240) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6581131785) (lf 6765864145661968) (lf 6581131785) (lf 6581131785)) (node (lf 8471209515) (lf 32265820236) (lf 8471209515) (lf 8471209515)) (node (lf 63069) (lf 62504558) (lf 63069) (lf 63069)) (node (lf 33355371) (lf 8177093236006972) (lf 33355371) (lf 33355371))) (node (node (lf 29031213192) (lf 50364446) (lf 29031213192) (lf 29031213192)) (node (lf 67207870) (lf 14596203128910) (lf 67207870) (lf 67207870)) (node (lf 27576869) (lf 34423809652) (lf 27576869) (lf 27576869)) (lf 17695061958848))) (node (node (node (lf 13351210519684) (lf 216393) (lf 13351210519684) (lf 13351210519684)) (node (lf 31855037069) (lf 65073210) (lf 31855037069) (lf 31855037069)) (node (lf 29717011141) (lf 16247764342798) (lf 29717011141) (lf 29717011141)) (node (lf 8882986311862476) (lf 25271760916) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 53288587) (lf 213375) (lf 53288587) (lf 53288587)) (node (lf 16654588274322) (lf 27400369182) (lf 16654588274322) (lf 16654588274322)) (node (lf 6128983214411523092) (lf 16247771682858) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34022484693) (lf 14319173532720) (lf 34022484693) (lf 34022484693))) (node (node (lf 27955371144) (lf 34129116176) (lf 27955371144) (lf 27955371144)) (node (lf 34007775917) (lf 8883527583068206) (lf 34007775917) (lf 34007775917)) (node (lf 108235) (lf 16385215355964) (lf 108235) (lf 108235)) (lf 34560407285)) (node (node (lf 25461265) (lf 52465704) (lf 25461265) (lf 25461265)) (node (lf 28642216581) (lf 15344343197704) (lf 28642216581) (lf 28642216581)) (node (lf 60132005) (lf 22852686856) (lf 60132005) (lf 60132005)) (lf 205077))) (node (node (node (lf 51714693) (lf 212315) (lf 51714693) (lf 51714693)) (node (lf 14914708015) (lf 33338486856) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853485732934) (lf 15350788818964) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288293551) (lf 25544391716) (lf 34288293551) (lf 34288293551))) (node (node (lf 27560057477) (lf 50366016) (lf 27560057477) (lf 27560057477)) (node (lf 25414690469) (lf 17350626701342) (lf 25414690469) (lf 25414690469)) (node (lf 6165082517612825622) (lf 31733897264) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780407) (lf 67200050) (lf 31780407) (lf 31780407))) (node (node (lf 24333593235) (lf 8950044010512400) (lf 24333593235) (lf 24333593235)) (node (lf 17062723103) (lf 17341768319030) (lf 17062723103) (lf 17062723103)) (node (lf 66435789) (lf 14527778299972) (lf 66435789) (lf 66435789)) (lf 9024618093459644)) (node (node (lf 15692245060228) (lf 55662676) (lf 15692245060228) (lf 15692245060228)) (node (lf 10890808901) (lf 16247762769928) (lf 10890808901) (lf 10890808901)) (node (lf 16267907625) (lf 6909074462504968) (lf 16267907625) (lf 16267907625)) (lf 200999))) (node (node (node (lf 43855495) (lf 201065) (lf 43855495) (lf 43855495)) (node (lf 32128196267) (lf 33341632596) (lf 32128196267) (lf 32128196267)) (node (lf 10892382737) (lf 16385209064484) (lf 10892382737) (lf 10892382737)) (node (lf 34557254353) (lf 31182082086) (lf 34557254353) (lf 34557254353))) (node (node (lf 11976553862278) (lf 51206240) (lf 11976553862278) (lf 11976553862278)) (node (lf 93751) (lf 33317483560) (lf 93751) (lf 93751)) (node (lf 111193) (lf 16385212734514) (lf 111193) (lf 111193)) (node (lf 13237654830239832) (lf 67209284) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 40185491) (lf 33325903896) (lf 40185491) (lf 40185491)) (node (lf 17480567057582) (lf 8880506341988416) (lf 17480567057582) (lf 17480567057582)) (node (lf 54851) (lf 34418303056) (lf 54851) (lf 54851)) (lf 9024755801373886)) (node (node (lf 15829952974470) (lf 33331671086) (lf 15829952974470) (lf 15829952974470)) (node (lf 28104297097) (lf 14525079255052) (lf 28104297097) (lf 28104297097)) (node (lf 29153899) (lf 34396463116) (lf 29153899) (lf 29153899)) (lf 202035)))) (node (node (node (node (lf 9739) (lf 209815) (lf 9739) (lf 9739)) (node (lf 31452649643) (lf 28501911606) (lf 31452649643) (lf 31452649643)) (node (lf 105037) (lf 29967802382) (lf 105037) (lf 105037)) (node (lf 32408721069) (lf 8386818906552334) (lf 32408721069) (lf 32408721069))) (node (node (lf 71179) (lf 217465) (lf 71179) (lf 71179)) (node (lf 91699) (lf 12530312829982) (lf 91699) (lf 91699)) (node (lf 16520779501712) (lf 16795915839526) (lf 16520779501712) (lf 16520779501712)) (node (lf 16271067701) (lf 54566960) (lf 16271067701) (lf 16271067701))) (node (node (lf 10884489741) (lf 45162512) (lf 10884489741) (lf 10884489741)) (node (lf 5660817894048289818) (lf 12530313882670) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 42523) (lf 131295) (lf 42523) (lf 42523)) (node (lf 66451179) (lf 17624179203132) (lf 66451179) (lf 66451179))) (node (node (lf 8138255) (lf 55617566) (lf 8138255) (lf 8138255)) (node (lf 102083) (lf 17074698121300) (lf 102083) (lf 102083)) (node (lf 30722629) (lf 18826139656) (lf 30722629) (lf 30722629)) (lf 203659))) (node (node (node (lf 5511685) (lf 213327) (lf 5511685) (lf 5511685)) (node (lf 16241060825228) (lf 27430787136) (lf 16241060825228) (lf 16241060825228)) (node (lf 31867640517) (lf 34415123470) (lf 31867640517) (lf 31867640517)) (node (lf 12886153764588590) (lf 67184660) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 72205) (lf 221567) (lf 72205) (lf 72205)) (node (lf 8201201189) (lf 34124362782) (lf 8201201189) (lf 8201201189)) (node (lf 8600134121530564) (lf 28366627888) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484548789) (lf 15969252575280) (lf 33484548789) (lf 33484548789))) (node (node (lf 13383187) (lf 17474107489296) (lf 13383187) (lf 13383187)) (node (lf 33873296044) (lf 16521175803956) (lf 33873296044) (lf 33873296044)) (node (lf 104091) (lf 14526166108222) (lf 104091) (lf 104091)) (lf 34023008957)) (node (node (lf 26147) (lf 49192) (lf 26147) (lf 26147)) (node (lf 8036632260609156) (lf 29966229512) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29150791) (lf 34395414536) (lf 29150791) (lf 29150791)) (lf 213279))) (node (node (node (lf 6907426824589445) (lf 211297) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14910510631) (lf 53526604) (lf 14910510631) (lf 14910510631)) (node (lf 32132931215) (lf 16385204870164) (lf 32132931215) (lf 32132931215)) (node (lf 8460704723606702) (lf 6909078220601380) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 6316368399) (lf 54101582) (lf 6316368399) (lf 6316368399)) (node (lf 32930883237) (lf 13217510218792) (lf 32930883237) (lf 32930883237)) (node (lf 126681) (lf 67216944) (lf 126681) (lf 126681)) (node (lf 65400551) (lf 8386961177345074) (lf 65400551) (lf 65400551))) (node (node (lf 28628560517) (lf 45166616) (lf 28628560517) (lf 28628560517)) (node (lf 8471207455) (lf 25795002426) (lf 8471207455) (lf 8471207455)) (node (lf 48719) (lf 16247778498628) (lf 48719) (lf 48719)) (lf 13449173914926142)) (node (node (lf 5299825684777029154) (lf 66148476) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 14112033289) (lf 16797518587912) (lf 14112033289) (lf 14112033289)) (node (lf 32407670473) (lf 17617454659592) (lf 32407670473) (lf 32407670473)) (lf 197931))) (node (node (node (lf 4757210232804084740) (lf 203117) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 32123997839) (lf 65073248) (lf 32123997839) (lf 32123997839)) (node (lf 13040392721) (lf 15347303863334) (lf 13040392721) (lf 13040392721)) (node (lf 16593399697616) (lf 17617462523942) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 14179603649670) (lf 26220216374) (lf 14179603649670) (lf 14179603649670)) (node (lf 10915272581735446) (lf 17480549957672) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 23374361) (lf 58554428) (lf 23374361) (lf 23374361)) (node (lf 34559355625) (lf 67227752) (lf 34559355625) (lf 34559355625))) (node (node (lf 48049799) (lf 13214557420568) (lf 48049799) (lf 48049799)) (node (lf 34141465774) (lf 16521178949696) (lf 34141465774) (lf 34141465774)) (node (lf 124645) (lf 16798746208360) (lf 124645) (lf 124645)) (lf 34560932545)) (node (node (lf 6587436553) (lf 47215668) (lf 6587436553) (lf 6587436553)) (node (lf 31329723081) (lf 14526153000972) (lf 31329723081) (lf 31329723081)) (node (lf 28087851) (lf 67180556) (lf 28087851) (lf 28087851)) (lf 219445)))) (node (node (node (node (lf 75397) (lf 220481) (lf 75397) (lf 75397)) (node (lf 25412589221) (lf 33870641206) (lf 25412589221) (lf 25412589221)) (node (lf 14654153293) (lf 14525079779342) (lf 14654153293) (lf 14654153293)) (node (lf 32408718029) (lf 22050523156) (lf 32408718029) (lf 32408718029))) (node (node (lf 11286027) (lf 211325) (lf 11286027) (lf 11286027)) (node (lf 5516420680164066322) (lf 17478134029342) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 108227) (lf 29975142442) (lf 108227) (lf 108227)) (node (lf 6705727163172169780) (lf 131120) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 21258769) (lf 37778448) (lf 21258769) (lf 21258769)) (node (lf 16794286651) (lf 23379080238) (lf 16794286651) (lf 16794286651)) (node (lf 114397) (lf 15350799304764) (lf 114397) (lf 114397)) (node (lf 129661) (lf 8599306777960516) (lf 129661) (lf 129661))) (node (node (lf 17055257) (lf 66123806) (lf 17055257) (lf 17055257)) (node (lf 5840188786643076100) (lf 17488603052128) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 19094576136) (lf 64344805) (lf 64344805)) (lf 200969))) (node (node (node (lf 18098693) (lf 211285) (lf 18098693) (lf 18098693)) (node (lf 6589011495) (lf 63012928) (lf 6589011495) (lf 6589011495)) (node (lf 7754883078391948) (lf 14522128550932) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32409245391) (lf 22323153956) (lf 32409245391) (lf 32409245391))) (node (node (lf 18427023725572) (lf 99870) (lf 18427023725572) (lf 18427023725572)) (node (lf 15717393957) (lf 32266296350) (lf 15717393957) (lf 15717393957)) (node (lf 8600133718083732) (lf 28369254448) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32943483573) (lf 34414305328) (lf 32943483573) (lf 32943483573))) (node (node (lf 47001235) (lf 32250023952) (lf 47001235) (lf 47001235)) (node (lf 8740697647) (lf 13218583966774) (lf 8740697647) (lf 8740697647)) (node (lf 25475669) (lf 15971288404030) (lf 25475669) (lf 25475669)) (lf 34560391869)) (node (node (lf 10280713976038404) (lf 66649128) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 54366919) (lf 58527752) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 26342361096) (lf 61198023) (lf 61198023)) (lf 220447))) (node (node (node (lf 10231303) (lf 218465) (lf 10231303) (lf 10231303)) (node (lf 8468057615) (lf 34144844876) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252632206) (lf 15347303339044) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409246441) (lf 43540518) (lf 32409246441) (lf 32409246441))) (node (node (lf 4865508142411944966) (lf 65111672) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32932981397) (lf 24184383528) (lf 32932981397) (lf 32932981397)) (node (lf 108183) (lf 14525089216562) (lf 108183) (lf 108183)) (node (lf 66973415) (lf 31187849276) (lf 66973415) (lf 66973415))) (node (node (lf 14588969297028) (lf 39875608) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062194735) (lf 33317503034) (lf 17062194735) (lf 17062194735)) (node (lf 130783) (lf 16797534316612) (lf 130783) (lf 130783)) (lf 34560931519)) (node (node (lf 24607805063) (lf 45642798) (lf 24607805063) (lf 24607805063)) (node (lf 5912387943877872648) (lf 15344344246284) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411273) (lf 7328126371634188) (lf 33481411273) (lf 33481411273)) (lf 207147))) (node (node (node (lf 4758337233298133508) (lf 197999) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 16378768215182) (lf 66183292) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105874065) (lf 58543142) (lf 28105874065) (lf 28105874065)) (node (lf 124531) (lf 25545964586) (lf 124531) (lf 124531))) (node (node (lf 6581132813) (lf 32267929172) (lf 6581132813) (lf 6581132813)) (node (lf 13081309170838) (lf 32266296360) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765065) (lf 58558532) (lf 31765065) (lf 31765065)) (node (lf 17625670871256) (lf 6909218880781372) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 9857674860046344) (lf 13764321644568) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17071665) (lf 14183080959048) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 16386969361516) (lf 118467) (lf 118467)) (lf 34560406257)) (node (node (lf 14105727525) (lf 27696077876) (lf 14105727525) (lf 14105727525)) (node (lf 8177095005538440) (lf 16246153205772) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65920747) (lf 8599299261767692) (lf 65920747) (lf 65920747)) (lf 219447)))) (node (node (node (node (lf 99975) (lf 206149) (lf 99975) (lf 99975)) (node (lf 31859235499) (lf 54041658) (lf 31859235499) (lf 31859235499)) (node (lf 5984586550283113540) (lf 14526153525262) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32408705709) (lf 38821908) (lf 32408705709) (lf 32408705709))) (node (node (lf 44898955) (lf 219517) (lf 44898955) (lf 44898955)) (node (lf 32662447763) (lf 32259992606) (lf 32662447763) (lf 32662447763)) (node (lf 15727897157) (lf 15349989276714) (lf 15727897157) (lf 15727897157)) (node (lf 34021435093) (lf 16243057784880) (lf 34021435093) (lf 34021435093))) (node (node (lf 28089588361) (lf 37797904) (lf 28089588361) (lf 28089588361)) (node (lf 21732013667380) (lf 13217518616622) (lf 21732013667380) (lf 21732013667380)) (node (lf 113307) (lf 15972898492476) (lf 113307) (lf 113307)) (lf 13378667733366844)) (node (node (lf 25461279) (lf 47212584) (lf 25461279) (lf 25461279)) (node (lf 27567426181) (lf 15343269451784) (lf 27567426181) (lf 27567426181)) (node (lf 62245573) (lf 11288260397064) (lf 62245573) (lf 62245573)) (lf 206093))) (node (node (node (lf 43324037) (lf 210263) (lf 43324037) (lf 43324037)) (node (lf 8468586023) (lf 27432884296) (lf 8468586023) (lf 8468586023)) (node (lf 8318658068973708) (lf 55388180) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32409243311) (lf 23933772836) (lf 32409243311) (lf 32409243311))) (node (node (lf 27560057483) (lf 51210292) (lf 27560057483) (lf 27560057483)) (node (lf 15719492117) (lf 33317503006) (lf 15719492117) (lf 15719492117)) (node (lf 45591) (lf 28374507568) (lf 45591) (lf 45591)) (node (lf 8742593090398388) (lf 25548061746) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 11422413333) (lf 8949356815739920) (lf 11422413333) (lf 11422413333)) (node (lf 8740695583) (lf 13218592358454) (lf 8740695583) (lf 8740695583)) (node (lf 32815701) (lf 16383605267518) (lf 32815701) (lf 32815701)) (lf 9024618900871356)) (node (node (lf 24204364420) (lf 88122) (lf 24204364420) (lf 24204364420)) (node (lf 54365831) (lf 14526151952392) (lf 54365831) (lf 54365831)) (node (lf 64868007) (lf 31979527176) (lf 64868007) (lf 64868007)) (lf 204069))) (node (node (node (lf 52236935) (lf 200035) (lf 52236935) (lf 52236935)) (node (lf 25681548967) (lf 33876932686) (lf 25681548967) (lf 25681548967)) (node (lf 10892384841) (lf 14527769911332) (lf 10892384841) (lf 10892384841)) (node (lf 32409244369) (lf 23934297126) (lf 32409244369) (lf 32409244369))) (node (node (lf 27821153927) (lf 51167262) (lf 27821153927) (lf 27821153927)) (node (lf 16792832795796) (lf 25786610728) (lf 16792832795796) (lf 16792832795796)) (node (lf 126663) (lf 15971285258290) (lf 126663) (lf 126663)) (node (lf 127609) (lf 26356516926) (lf 127609) (lf 127609))) (node (node (lf 14592728181380) (lf 27688737816) (lf 14592728181380) (lf 14592728181380)) (node (lf 34276212407) (lf 17488603052090) (lf 34276212407) (lf 34276212407)) (node (lf 58981) (lf 15972903735376) (lf 58981) (lf 58981)) (lf 34290392767)) (node (node (lf 24473325190) (lf 27694505006) (lf 24473325190) (lf 24473325190)) (node (lf 27030030985) (lf 29967278092) (lf 27030030985) (lf 27030030985)) (node (lf 17073763371208) (lf 12938067861516) (lf 17073763371208) (lf 17073763371208)) (lf 203057))) (node (node (node (lf 20573393541) (lf 218023) (lf 20573393541) (lf 20573393541)) (node (lf 6589010449) (lf 34157427836) (lf 6589010449) (lf 6589010449)) (node (lf 32401365705) (lf 14526159816742) (lf 32401365705) (lf 32401365705)) (node (lf 65923827) (lf 8598066337709098) (lf 65923827) (lf 65923827))) (node (node (lf 10876100105) (lf 34154317438) (lf 10876100105) (lf 10876100105)) (node (lf 16930540702870) (lf 34154282024) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994457) (lf 60931688) (lf 56994457) (lf 56994457)) (node (lf 128635) (lf 7331843665856572) (lf 128635) (lf 128635))) (node (node (lf 14863981684872) (lf 45636638) (lf 14863981684872) (lf 14863981684872)) (node (lf 50691260) (lf 14183617829964) (lf 50691260) (lf 50691260)) (node (lf 16661580728514) (lf 34421718636) (lf 16661580728514) (lf 16661580728514)) (lf 17695063011568)) (node (node (lf 10488934797427722) (lf 33333243956) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 104011) (lf 16797519636492) (lf 104011) (lf 104011)) (node (lf 61707947) (lf 6626363338413070) (lf 61707947) (lf 61707947)) (lf 215355))))) (node (node (node (node (node (lf 5637) (lf 203069) (lf 5637) (lf 5637)) (node (lf 31587130027) (lf 26891292726) (lf 31587130027) (lf 31587130027)) (node (lf 61710027) (lf 15346492262414) (lf 61710027) (lf 61710027)) (node (lf 25030561158220) (lf 34396987406) (lf 25030561158220) (lf 25030561158220))) (node (node (lf 13764332424324) (lf 213369) (lf 13764332424324) (lf 13764332424324)) (node (lf 20897309675536) (lf 33855393822) (lf 20897309675536) (lf 20897309675536)) (node (lf 14390073069712) (lf 16246160021542) (lf 14390073069712) (lf 14390073069712)) (node (lf 125557) (lf 49313840) (lf 125557) (lf 125557))) (node (node (lf 10876099081) (lf 10464712994832) (lf 10876099081) (lf 10876099081)) (node (lf 5658706694147429402) (lf 7471479764576302) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 47643) (lf 64071284) (lf 47643) (lf 47643)) (node (lf 33355323) (lf 17620152655932) (lf 33355323) (lf 33355323))) (node (node (lf 15482395) (lf 52465694) (lf 15482395) (lf 15482395)) (node (lf 67207868) (lf 32266305614) (lf 67207868) (lf 67207868)) (node (lf 30726757) (lf 34423815796) (lf 30726757) (lf 30726757)) (lf 17694793523392))) (node (node (node (lf 68101) (lf 211277) (lf 68101) (lf 68101)) (node (lf 31859235469) (lf 66123834) (lf 31859235469) (lf 31859235469)) (node (lf 31864494789) (lf 16383592684558) (lf 31864494789) (lf 31864494789)) (node (lf 8882779749193900) (lf 25540197396) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 44906123) (lf 215423) (lf 44906123) (lf 44906123)) (node (lf 32527967890) (lf 28476208158) (lf 32527967890) (lf 32527967890)) (node (lf 29718055573) (lf 16385210637354) (lf 29718055573) (lf 29718055573)) (node (lf 34022484661) (lf 16243326221360) (lf 34022484661) (lf 34022484661))) (node (node (lf 27955370120) (lf 19337853968) (lf 27955370120) (lf 27955370120)) (node (lf 34006723245) (lf 8949361647578164) (lf 34006723245) (lf 34006723245)) (node (lf 128723) (lf 16795921606716) (lf 128723) (lf 128723)) (lf 34560407277)) (node (node (lf 18979) (lf 53516328) (lf 18979) (lf 18979)) (node (lf 8036632798268098) (lf 15346490689544) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118375) (lf 35676168) (lf 118375) (lf 118375)) (lf 213273))) (node (node (node (lf 43330181) (lf 215387) (lf 43330181) (lf 43330181)) (node (lf 14911036943) (lf 33875359816) (lf 14911036943) (lf 14911036943)) (node (lf 6020121941324106766) (lf 15972888006676) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288291503) (lf 31181557796) (lf 34288291503) (lf 34288291503))) (node (node (lf 14038137640068) (lf 51216448) (lf 14038137640068) (lf 14038137640068)) (node (lf 25414690453) (lf 17488603052062) (lf 25414690453) (lf 25414690453)) (node (lf 111315) (lf 32002333744) (lf 111315) (lf 111315)) (node (lf 33353271) (lf 6697973865543730) (lf 33353271) (lf 33353271))) (node (node (lf 28628560531) (lf 17349558204432) (lf 28628560531) (lf 28628560531)) (node (lf 8471211567) (lf 17479207796790) (lf 8471211567) (lf 8471211567)) (node (lf 33880910028) (lf 15352412020804) (lf 33880910028) (lf 33880910028)) (lf 130687)) (node (node (lf 85543) (lf 88160) (lf 85543) (lf 85543)) (node (lf 14112034373) (lf 16383591111688) (lf 14112034373) (lf 14112034373)) (node (lf 12674634408839208) (lf 7331286930716680) (lf 12674634408839208) (lf 12674634408839208)) (lf 202023))) (node (node (node (lf 52252295) (lf 209257) (lf 52252295) (lf 52252295)) (node (lf 32123999887) (lf 33878505556) (lf 32123999887) (lf 32123999887)) (node (lf 13040393745) (lf 16795915315236) (lf 13040393745) (lf 13040393745)) (node (lf 34557252305) (lf 32792700966) (lf 34557252305) (lf 34557252305))) (node (node (lf 14175577117830) (lf 32263461934) (lf 14175577117830) (lf 14175577117830)) (node (lf 8470160935) (lf 33855403048) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 16797529598002) (lf 25473621) (lf 25473621)) (node (lf 25854794584152) (lf 31193092176) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 40185479) (lf 33862776856) (lf 40185479) (lf 40185479)) (node (lf 34141732534) (lf 14182007217216) (lf 34141732534) (lf 34141732534)) (node (lf 6381115388755739682) (lf 16248990390376) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 8989227831901374)) (node (node (lf 6587436581) (lf 33868544046) (lf 6587436581) (lf 6587436581)) (node (lf 31329718981) (lf 15349712975884) (lf 31329718981) (lf 31329718981)) (node (lf 28628523) (lf 25269663756) (lf 28628523) (lf 28628523)) (lf 205107)))) (node (node (node (node (lf 4650039322884967428) (lf 211265) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16103756617354) (lf 47759414) (lf 16103756617354) (lf 16103756617354)) (node (lf 14649955909) (lf 15348371317774) (lf 14649955909) (lf 14649955909)) (node (lf 34019333805) (lf 17617456232462) (lf 34019333805) (lf 34019333805))) (node (node (lf 3938827) (lf 219513) (lf 3938827) (lf 3938827)) (node (lf 7933291059) (lf 23369112606) (lf 7933291059) (lf 7933291059)) (node (lf 108115) (lf 16797526452262) (lf 108115) (lf 108115)) (node (lf 16271059509) (lf 60870704) (lf 16271059509) (lf 16271059509))) (node (node (lf 12853769) (lf 23391656976) (lf 12853769) (lf 12853769)) (node (lf 5660817893911712794) (lf 6767929756511278) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 63051) (lf 14525360274492) (lf 63051) (lf 63051)) (node (lf 66975475) (lf 17620153180222) (lf 66975475) (lf 66975475))) (node (node (lf 16530959) (lf 49182) (lf 16530959) (lf 16530959)) (node (lf 104131) (lf 17349576030292) (lf 104131) (lf 104131)) (node (lf 30722597) (lf 6624300948789256) (lf 30722597) (lf 30722597)) (lf 205711))) (node (node (node (lf 9705989) (lf 215375) (lf 9705989) (lf 9705989)) (node (lf 16243074880652) (lf 27699223616) (lf 16243074880652) (lf 16243074880652)) (node (lf 29715958413) (lf 34418269198) (lf 29715958413) (lf 29715958413)) (node (lf 12885122300288046) (lf 8597925945964564) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 18418970661892) (lf 51191824) (lf 18418970661892) (lf 18418970661892)) (node (lf 8201201173) (lf 25795002398) (lf 8201201173) (lf 8201201173)) (node (lf 7755433910044820) (lf 29977240624) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34021427925) (lf 16793889441840) (lf 34021427925) (lf 34021427925))) (node (node (lf 39660179) (lf 14038120550416) (lf 39660179) (lf 39660179)) (node (lf 33872505004) (lf 17341499883572) (lf 33872505004) (lf 33872505004)) (node (lf 128667) (lf 15350799829054) (lf 128667) (lf 128667)) (lf 34560404205)) (node (node (lf 84517) (lf 122920) (lf 84517) (lf 84517)) (node (lf 8036632797480068) (lf 15348369744904) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 23926432776) (lf 29150759) (lf 29150759)) (lf 215327))) (node (node (node (lf 69127) (lf 213345) (lf 69127) (lf 69127)) (node (lf 8468059663) (lf 63019084) (lf 8468059663) (lf 8468059663)) (node (lf 32132404935) (lf 34418272276) (lf 32132404935) (lf 32132404935)) (node (lf 8953355324464302) (lf 8597928093448228) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 10611335695) (lf 55674452) (lf 10611335695) (lf 10611335695)) (node (lf 32930883221) (lf 14179586563112) (lf 32930883221) (lf 32930883221)) (node (lf 111255) (lf 67223088) (lf 111255) (lf 111255)) (node (lf 65400503) (lf 25550683196) (lf 65400503) (lf 65400503))) (node (node (lf 28635902613) (lf 23393754136) (lf 28635902613) (lf 28635902613)) (node (lf 17062196783) (lf 17068231524410) (lf 17062196783) (lf 17062196783)) (node (lf 65119) (lf 16383606840388) (lf 65119) (lf 65119)) (lf 13449173378055230)) (node (node (lf 5299825134215644166) (lf 66672766) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14114132489) (lf 34418266120) (lf 14114132489) (lf 14114132489)) (node (lf 33481412297) (lf 9776968768524) (lf 33481412297) (lf 33481412297)) (lf 199979))) (node (node (node (lf 4758337232222555140) (lf 204141) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32128196239) (lf 66123872) (lf 32128196239) (lf 32128196239)) (node (lf 13040390673) (lf 29974093862) (lf 13040390673) (lf 13040390673)) (node (lf 17624595028176) (lf 12942094393386) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 74257) (lf 51167290) (lf 74257) (lf 74257)) (node (lf 10915272581729302) (lf 27405621288) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473609) (lf 55409726) (lf 25473609) (lf 25473609)) (node (lf 33484559065) (lf 32811051116) (lf 33484559065) (lf 33484559065))) (node (node (lf 12527385519238) (lf 20426275864) (lf 12527385519238) (lf 12527385519238)) (node (lf 98881) (lf 32262635584) (lf 98881) (lf 98881)) (node (lf 117443) (lf 16798749354088) (lf 117443) (lf 117443)) (lf 34560930545)) (node (node (lf 14105727527) (lf 25817022516) (lf 14105727527) (lf 14105727527)) (node (lf 31327621769) (lf 15350786721804) (lf 31327621769) (lf 31327621769)) (node (lf 62773995) (lf 7331287467587596) (lf 62773995) (lf 62773995)) (lf 210231)))) (node (node (node (node (lf 99973) (lf 222127) (lf 99973) (lf 99973)) (node (lf 23264578189) (lf 34139077686) (lf 23264578189) (lf 23264578189)) (node (lf 14651005453) (lf 15349713500174) (lf 14651005453) (lf 14651005453)) (node (lf 32408717997) (lf 6625951826855956) (lf 32408717997) (lf 32408717997))) (node (node (lf 19682827) (lf 212349) (lf 19682827) (lf 19682827)) (node (lf 5516420955041973266) (lf 32259467294) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 124627) (lf 55399466) (lf 124627) (lf 124627)) (node (lf 34022484723) (lf 13494268229680) (lf 34022484723) (lf 34022484723))) (node (node (lf 19499129481) (lf 25807585296) (lf 19499129481) (lf 19499129481)) (node (lf 16793237045) (lf 17065815602222) (lf 16793237045) (lf 16793237045)) (node (lf 113363) (lf 14527776202812) (lf 113363) (lf 113363)) (node (lf 16807942717) (lf 8601368362277956) (lf 16807942717) (lf 16807942717))) (node (node (lf 25443865) (lf 66649118) (lf 25443865) (lf 25443865)) (node (lf 5840189336398889988) (lf 17350657112184) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 17611280620552) (lf 61196997) (lf 61196997)) (lf 206089))) (node (node (node (lf 18106885) (lf 212309) (lf 18106885) (lf 18106885)) (node (lf 8468586027) (lf 33336389696) (lf 8468586027) (lf 8468586027)) (node (lf 8317833031813260) (lf 15347299144724) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32409245359) (lf 6626091413294116) (lf 32409245359) (lf 32409245359))) (node (node (lf 18427024513540) (lf 34344) (lf 18427024513540) (lf 18427024513540)) (node (lf 15717393941) (lf 17344989535262) (lf 15717393941) (lf 15717393941)) (node (lf 45651) (lf 29980392496) (lf 45651) (lf 45651)) (node (lf 8883537143515348) (lf 16799258171440) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 47003283) (lf 13767018582032) (lf 47003283) (lf 47003283)) (node (lf 8740697631) (lf 24452822070) (lf 8740697631) (lf 8740697631)) (node (lf 25475661) (lf 15972899016766) (lf 25475661) (lf 25475661)) (lf 34021431997)) (node (node (lf 10280715586651140) (lf 45701166) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 60658375) (lf 15349711927304) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 27952979976) (lf 61197991) (lf 61197991)) (lf 198949))) (node (node (node (lf 37556871) (lf 220075) (lf 37556871) (lf 37556871)) (node (lf 14914706983) (lf 54050894) (lf 14914706983) (lf 14914706983)) (node (lf 8389164252630158) (lf 29973569572) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34557255405) (lf 12941557522470) (lf 34557255405) (lf 34557255405))) (node (node (lf 23526186635) (lf 66160252) (lf 23526186635) (lf 23526186635)) (node (lf 32930876053) (lf 13218583964712) (lf 32930876053) (lf 32930876053)) (node (lf 114375) (lf 13080613125170) (lf 114375) (lf 114375)) (node (lf 66973367) (lf 31724722236) (lf 66973367) (lf 66973367))) (node (node (lf 14592728181394) (lf 25809682456) (lf 14592728181394) (lf 14592728181394)) (node (lf 17062194719) (lf 33855422522) (lf 17062194719) (lf 17062194719)) (node (lf 12391577405141072) (lf 34415151172) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560929519)) (node (node (lf 31052357287) (lf 25815449646) (lf 31052357287) (lf 31052357287)) (node (lf 5912387943877871624) (lf 15346760174604) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33483510473) (lf 17611281669132) (lf 33483510473) (lf 33483510473)) (lf 208171))) (node (node (node (lf 20573393543) (lf 201071) (lf 20573393543) (lf 20573393543)) (node (lf 16380782793870) (lf 66707582) (lf 16380782793870) (lf 16380782793870)) (node (lf 32401366729) (lf 14525086070822) (lf 32401366729) (lf 32401366729)) (node (lf 30729779) (lf 67195946) (lf 30729779) (lf 30729779))) (node (node (lf 10876100109) (lf 63014496) (lf 10876100109) (lf 10876100109)) (node (lf 16930540709030) (lf 32267872296) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765017) (lf 55418960) (lf 31765017) (lf 31765017)) (node (lf 17144231350488) (lf 7331431348993084) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 20574972553) (lf 8740313239693336) (lf 20574972553) (lf 20574972553)) (node (lf 17070641) (lf 16520375737416) (lf 17070641) (lf 17070641)) (node (lf 124651) (lf 16799283079276) (lf 124651) (lf 124651)) (lf 34560406209)) (node (node (lf 14103628297) (lf 28501387316) (lf 14103628297) (lf 14103628297)) (node (lf 8177644761352328) (lf 16247763818508) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772939) (lf 8600948529221644) (lf 62772939) (lf 62772939)) (lf 220471)))) (node (node (node (node (lf 75403) (lf 209221) (lf 75403) (lf 75403)) (node (lf 31855040141) (lf 55617594) (lf 31855040141) (lf 31855040141)) (node (lf 5984022775292528652) (lf 15350787246094) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 34019330733) (lf 23929578516) (lf 34019330733) (lf 34019330733))) (node (node (lf 53287563) (lf 221565) (lf 53287563) (lf 53287563)) (node (lf 32662972051) (lf 17341768297502) (lf 32662972051) (lf 32662972051)) (node (lf 15725791765) (lf 15350794586154) (lf 15725791765) (lf 15725791765)) (node (lf 34021435061) (lf 16380497262640) (lf 34021435061) (lf 34021435061))) (node (node (lf 19498866824) (lf 62988304) (lf 19498866824) (lf 19498866824)) (node (lf 21732014455348) (lf 8950048037044270) (lf 21732014455348) (lf 21732014455348)) (node (lf 114379) (lf 16246165788732) (lf 114379) (lf 114379)) (lf 13378667731269692)) (node (node (lf 17052177) (lf 47737896) (lf 17052177) (lf 17052177)) (node (lf 30791799493) (lf 14518904167432) (lf 30791799493) (lf 30791799493)) (node (lf 62245541) (lf 22047377416) (lf 62245541) (lf 62245541)) (lf 208141))) (node (node (node (lf 51712645) (lf 214359) (lf 51712645) (lf 51712645)) (node (lf 6589009423) (lf 28506630216) (lf 6589009423) (lf 6589009423)) (node (lf 14919441935) (lf 58533908) (lf 14919441935) (lf 14919441935)) (node (lf 34288819919) (lf 6626916047021092) (lf 34288819919) (lf 34288819919))) (node (node (lf 23257750149) (lf 51211318) (lf 23257750149) (lf 23257750149)) (node (lf 15717386773) (lf 33855422494) (lf 15717386773) (lf 15717386773)) (node (lf 61011) (lf 29985120304) (lf 61011) (lf 61011)) (node (lf 8883330578753716) (lf 31722100786) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 11422411269) (lf 14038120559632) (lf 11422411269) (lf 11422411269)) (node (lf 17062723127) (lf 8950049110786102) (lf 17062723127) (lf 17062723127)) (node (lf 32815693) (lf 16385215880254) (lf 32815693) (lf 32815693)) (lf 9024618900863164)) (node (node (lf 30648916133) (lf 50419776) (lf 30648916133) (lf 30648916133)) (node (lf 60657287) (lf 15352396292104) (lf 60657287) (lf 60657287)) (node (lf 60657319) (lf 32784836616) (lf 60657319) (lf 60657319)) (lf 207141))) (node (node (node (lf 39657095) (lf 202083) (lf 39657095) (lf 39657095)) (node (lf 23533014671) (lf 34145369166) (lf 23533014671) (lf 23533014671)) (node (lf 13040393805) (lf 15971281588260) (lf 13040393805) (lf 13040393805)) (node (lf 34557255377) (lf 25276479526) (lf 34557255377) (lf 34557255377))) (node (node (lf 27829019279) (lf 51167272) (lf 27829019279) (lf 27829019279)) (node (lf 16791892478100) (lf 28476208168) (lf 16791892478100) (lf 16791892478100)) (node (lf 102039) (lf 15972895871026) (lf 102039) (lf 102039)) (node (lf 13237654830239832) (lf 31725246526) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 8139287) (lf 28494047256) (lf 8139287) (lf 8139287)) (node (lf 34276212399) (lf 7261750335934528) (lf 34276212399) (lf 34276212399)) (node (lf 51779) (lf 16246171031632) (lf 51779) (lf 51779)) (lf 9024756340350174)) (node (node (lf 30917876903) (lf 28499814446) (lf 30917876903) (lf 30917876903)) (node (lf 31327621831) (lf 15348370793484) (lf 31327621831) (lf 31327621831)) (node (lf 17074703682760) (lf 13075507339276) (lf 17074703682760) (lf 17074703682760)) (lf 207153))) (node (node (node (lf 27017941637) (lf 202101) (lf 27017941637) (lf 27017941637)) (node (lf 8737021457) (lf 23365963806) (lf 8737021457) (lf 8737021457)) (node (lf 28105347729) (lf 15350793537574) (lf 28105347729) (lf 28105347729)) (node (lf 64349875) (lf 8598478654572586) (lf 64349875) (lf 64349875))) (node (node (lf 12853775) (lf 20438855696) (lf 12853775) (lf 12853775)) (node (lf 8471737899) (lf 17066903007286) (lf 8471737899) (lf 8471737899)) (node (lf 65385161) (lf 61974124) (lf 65385161) (lf 65385161)) (node (lf 33356411) (lf 8176268602279996) (lf 33356411) (lf 33356411))) (node (node (lf 29031214228) (lf 47212574) (lf 29031214228) (lf 29031214228)) (node (lf 34410429628) (lf 16520376785996) (lf 34410429628) (lf 34410429628)) (node (lf 117349) (lf 16799554660462) (lf 117349) (lf 117349)) (lf 9059872261923008)) (node (node (lf 10492234943714850) (lf 33870116916) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 20748875) (lf 34415122444) (lf 20748875) (lf 20748875)) (node (lf 8812479994762410) (lf 37249038) (lf 8812479994762410) (lf 8812479994762410)) (lf 219451))))) (node (node (node (node (node (lf 9733) (lf 205117) (lf 9733) (lf 9733)) (node (lf 31586604683) (lf 27428165686) (lf 31586604683) (lf 31586604683)) (node (lf 54367883) (lf 15346760698894) (lf 54367883) (lf 54367883)) (node (lf 25030561155148) (lf 27954552846) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 13764334260870) (lf 214393) (lf 13764334260870) (lf 13764334260870)) (node (lf 20899323730960) (lf 34124353566) (lf 20899323730960) (lf 20899323730960)) (node (lf 16520780028048) (lf 16247770634278) (lf 16520780028048) (lf 16520780028048)) (node (lf 16808995413) (lf 49839152) (lf 16808995413) (lf 16808995413))) (node (node (lf 12853773) (lf 37764112) (lf 12853773) (lf 12853773)) (node (lf 5660817894048293930) (lf 8738117169211438) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 42571) (lf 64077428) (lf 42571) (lf 42571)) (node (lf 66976507) (lf 8389848737566780) (lf 66976507) (lf 66976507))) (node (node (lf 40707210) (lf 53516318) (lf 40707210) (lf 40707210)) (node (lf 35395) (lf 17070915895380) (lf 35395) (lf 35395)) (node (lf 28625477) (lf 5005819820644360) (lf 28625477) (lf 28625477)) (lf 199555))) (node (node (node (lf 3412485) (lf 212301) (lf 3412485) (lf 3412485)) (node (lf 12942525941900) (lf 66649146) (lf 12942525941900) (lf 12942525941900)) (node (lf 28105345677) (lf 16385203297294) (lf 28105345677) (lf 28105345677)) (node (lf 122479) (lf 31714236436) (lf 122479) (lf 122479))) (node (node (lf 53302923) (lf 217471) (lf 53302923) (lf 53302923)) (node (lf 32528492178) (lf 25195550) (lf 32528492178) (lf 32528492178)) (node (lf 32941386389) (lf 16797527500842) (lf 32941386389) (lf 32941386389)) (node (lf 33484557013) (lf 16380765699120) (lf 33484557013) (lf 33484557013))) (node (node (lf 13380115) (lf 23123213328) (lf 13380115) (lf 13380115)) (node (lf 25819441324) (lf 13218323922996) (lf 25819441324) (lf 25819441324)) (node (lf 108187) (lf 34415147068) (lf 108187) (lf 108187)) (lf 34560407229)) (node (node (lf 20003) (lf 54041640) (lf 20003) (lf 20003)) (node (lf 7473132551373956) (lf 15346759126024) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29151847) (lf 12937530990600) (lf 29151847) (lf 29151847)) (lf 214297))) (node (node (node (lf 51718789) (lf 218459) (lf 51718789) (lf 51718789)) (node (lf 8468059687) (lf 34143796296) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485732878) (lf 16246155302932) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288279215) (lf 32792176676) (lf 34288279215) (lf 34288279215))) (node (node (lf 14041895736452) (lf 52528712) (lf 14041895736452) (lf 14041895736452)) (node (lf 32932981427) (lf 12530312829992) (lf 32932981427) (lf 32932981427)) (node (lf 114393) (lf 32804497456) (lf 114393) (lf 114393)) (node (lf 65400563) (lf 8597929972496434) (lf 65400563) (lf 65400563))) (node (node (lf 28635900563) (lf 39861272) (lf 28635900563) (lf 28635900563)) (node (lf 8471211551) (lf 8954172279420982) (lf 8471211551) (lf 8471211551)) (node (lf 114271) (lf 15972900589636) (lf 114271) (lf 114271)) (lf 13449173917031518)) (node (node (lf 7394316839) (lf 123052) (lf 7394316839) (lf 7394316839)) (node (lf 14114132549) (lf 16385201724424) (lf 14114132549) (lf 14114132549)) (node (lf 12673603213496360) (lf 8175711867140104) (lf 12673603213496360) (lf 12673603213496360)) (lf 207143))) (node (node (node (lf 70153) (lf 199021) (lf 70153) (lf 70153)) (node (lf 25681546895) (lf 34146942036) (lf 25681546895) (lf 25681546895)) (node (lf 13040392777) (lf 16797525927972) (lf 13040392777) (lf 13040392777)) (node (lf 9023792654438608) (lf 67193894) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 14179603914378) (lf 26219692084) (lf 14179603914378) (lf 14179603914378)) (node (lf 10911423350197270) (lf 25795002408) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 23374409) (lf 49325628) (lf 23374409) (lf 23374409)) (node (lf 25854794059864) (lf 67215440) (lf 25854794059864) (lf 25854794059864))) (node (node (lf 48050839) (lf 34131213336) (lf 48050839) (lf 48050839)) (node (lf 34141732526) (lf 16520373640256) (lf 34141732526) (lf 34141732526)) (node (lf 118501) (lf 16248993536104) (lf 118501) (lf 118501)) (lf 34560932601)) (node (node (lf 5513169417) (lf 34136980526) (lf 5513169417) (lf 5513169417)) (node (lf 29178038921) (lf 14525347691532) (lf 29178038921) (lf 29178038921)) (node (lf 29152811) (lf 25538100236) (lf 29152811) (lf 29152811)) (lf 207155)))) (node (node (node (node (lf 69253) (lf 213313) (lf 69253) (lf 69253)) (node (lf 31452124810) (lf 63007798) (lf 31452124810) (lf 31452124810)) (node (lf 14651005509) (lf 55385102) (lf 14651005509) (lf 14651005509)) (node (lf 31871310509) (lf 8600948797657102) (lf 31871310509) (lf 31871310509))) (node (node (lf 11278859) (lf 199555) (lf 11278859) (lf 11278859)) (node (lf 5514450355327091730) (lf 13217510218782) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 43603) (lf 34415135782) (lf 43603) (lf 43603)) (node (lf 16807930421) (lf 62446640) (lf 16807930421) (lf 16807930421))) (node (node (lf 21242377) (lf 24196966416) (lf 21242377) (lf 21242377)) (node (lf 96829) (lf 8949360842271790) (lf 96829) (lf 96829)) (node (lf 63003) (lf 15349993995324) (lf 63003) (lf 63003)) (node (lf 66975467) (lf 8600955240108094) (lf 66975467) (lf 66975467))) (node (node (lf 5155429569463331854) (lf 122910) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 100933) (lf 33885845600) (lf 100933) (lf 100933)) (node (lf 26511909) (lf 17611012184072) (lf 26511909) (lf 26511909)) (lf 206083))) (node (node (node (lf 18094597) (lf 216399) (lf 18094597) (lf 18094597)) (node (lf 16243074877580) (lf 28504533056) (lf 16243074877580) (lf 16243074877580)) (node (lf 31863442061) (lf 14521860114452) (lf 31863442061) (lf 31863442061)) (node (lf 12886153764576302) (lf 17617457805332) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 9434636550935556) (lf 51195928) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 15719492147) (lf 17480549957662) (lf 15719492147) (lf 15719492147)) (node (lf 8600134121530516) (lf 108080) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34021427893) (lf 34411153456) (lf 34021427893) (lf 34021427893))) (node (node (lf 40708755) (lf 14175560028176) (lf 40708755) (lf 40708755)) (node (lf 97855) (lf 17074689732660) (lf 97855) (lf 97855)) (node (lf 8811378329097370) (lf 14527776727102) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560404157)) (node (node (lf 10277415441155076) (lf 65073192) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 101959) (lf 35694088) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 25268615176) (lf 62771943) (lf 62771943)) (lf 217375))) (node (node (node (lf 3936775) (lf 215393) (lf 3936775) (lf 3936775)) (node (lf 14914706987) (lf 33339535436) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252632262) (lf 14522132745252) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8953355323415726) (lf 17617461999652) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 10615529999) (lf 99936) (lf 10615529999) (lf 10615529999)) (node (lf 25414683285) (lf 32257891368) (lf 25414683285) (lf 25414683285)) (node (lf 108231) (lf 55403570) (lf 108231) (lf 108231)) (node (lf 66973427) (lf 26355992636) (lf 66973427) (lf 66973427))) (node (node (lf 28635900549) (lf 24199063576) (lf 28635900549) (lf 28635900549)) (node (lf 17062196767) (lf 17343110479930) (lf 17062196767) (lf 17062196767)) (node (lf 48671) (lf 16385217453124) (lf 48671) (lf 48671)) (lf 6885977045520137278)) (node (node (lf 5299825683971458054) (lf 24204830766) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5912387943877872708) (lf 15343538936844) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33483510501) (lf 19095624716) (lf 33483510501) (lf 33483510501)) (lf 203051))) (node (node (node (lf 4758337233296296964) (lf 207213) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 13080233331854) (lf 66649184) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105874121) (lf 14523743888422) (lf 28105874121) (lf 28105874121)) (node (lf 17624595026128) (lf 13079533871146) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 2285640201) (lf 63014458) (lf 2285640201) (lf 2285640201)) (node (lf 25683650215) (lf 17344721098792) (lf 25683650215) (lf 25683650215)) (node (lf 31769177) (lf 58555454) (lf 31769177) (lf 31769177)) (node (lf 9024343486091480) (lf 67229804) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 78361) (lf 20426290200) (lf 78361) (lf 78361)) (node (lf 8740698673) (lf 17480549974080) (lf 8740698673) (lf 8740698673)) (node (lf 120551) (lf 34420663912) (lf 120551) (lf 120551)) (lf 34560930497)) (node (node (lf 14103629321) (lf 26890768436) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701663940) (lf 15352397340684) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 17617455708172) (lf 65919723) (lf 65919723)) (lf 213303)))) (node (node (node (node (lf 71303) (lf 198981) (lf 71303) (lf 71303)) (node (lf 31855040165) (lf 50364474) (lf 31855040165) (lf 31855040165)) (node (lf 14649952781) (lf 14525348215822) (lf 14649952781) (lf 14649952781)) (node (lf 34020383437) (lf 8596276678510612) (lf 34020383437) (lf 34020383437))) (node (node (lf 37558923) (lf 213919) (lf 37558923) (lf 37558923)) (node (lf 24609384083) (lf 24442858526) (lf 24609384083) (lf 24609384083)) (node (lf 108179) (lf 58545194) (lf 108179) (lf 108179)) (node (lf 33484564181) (lf 14318905096240) (lf 33484564181) (lf 33484564181))) (node (node (lf 28089589389) (lf 26881331216) (lf 28089589389) (lf 28089589389)) (node (lf 16794286645) (lf 17478134035502) (lf 16794286645) (lf 16794286645)) (node (lf 113355) (lf 15352409923644) (lf 113355) (lf 113355)) (lf 13378667733375068)) (node (node (lf 17055249) (lf 88104) (lf 17055249) (lf 17055249)) (node (lf 5840189336935760900) (lf 8954181137791096) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 19899885576) (lf 61196965) (lf 61196965)) (lf 198925))) (node (node (node (lf 37032581) (lf 214357) (lf 37032581) (lf 37032581)) (node (lf 6589011471) (lf 33873262656) (lf 6589011471) (lf 6589011471)) (node (lf 8318658068976780) (lf 28358762516) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 34288819943) (lf 43016228) (lf 34288819943) (lf 34288819943))) (node (node (lf 23257750155) (lf 99880) (lf 23257750155) (lf 23257750155)) (node (lf 8201194005) (lf 17345794844702) (lf 8201194005) (lf 8201194005)) (node (lf 45639) (lf 28371355696) (lf 45639) (lf 45639)) (node (lf 8883537143515316) (lf 16799526607920) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 7400970914441363) (lf 14041896491024) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17062723131) (lf 17341768299574) (lf 17062723131) (lf 17062723131)) (node (lf 32817757) (lf 16246166313022) (lf 32817757) (lf 32817757)) (lf 34021423805)) (node (node (lf 24338844293) (lf 47274036) (lf 24338844293) (lf 24338844293)) (node (lf 52792967) (lf 14525346642952) (lf 52792967) (lf 52792967)) (node (lf 64872167) (lf 31174217736) (lf 64872167) (lf 64872167)) (lf 199973))) (node (node (node (lf 39654023) (lf 221537) (lf 39654023) (lf 39654023)) (node (lf 14910508559) (lf 63020110) (lf 14910508559) (lf 14910508559)) (node (lf 8389164117101710) (lf 55396388) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409246417) (lf 13078997000230) (lf 32409246417) (lf 32409246417))) (node (node (lf 27821153931) (lf 66684542) (lf 27821153931) (lf 27821153931)) (node (lf 12943601780884) (lf 24452820008) (lf 12943601780884) (lf 12943601780884)) (node (lf 126687) (lf 14526162962482) (lf 126687) (lf 126687)) (node (lf 64868023) (lf 32798468156) (lf 64868023) (lf 64868023))) (node (node (lf 7471476828873860) (lf 26883428376) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 17062190623) (lf 34124382266) (lf 17062190623) (lf 17062190623)) (node (lf 52837) (lf 34418296900) (lf 52837) (lf 52837)) (lf 34560925375)) (node (node (lf 31050256007) (lf 26889195566) (lf 31050256007) (lf 31050256007)) (node (lf 28104298181) (lf 15347297047564) (lf 28104298181) (lf 28104298181)) (node (lf 17074703682788) (lf 8596687921632268) (lf 17074703682788) (lf 17074703682788)) (lf 198961))) (node (node (node (lf 27015844487) (lf 205711) (lf 27015844487) (lf 27015844487)) (node (lf 16380782791822) (lf 33887942776) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105872017) (lf 15349719791654) (lf 28105872017) (lf 28105872017)) (node (lf 31254067) (lf 8386822664648746) (lf 31254067) (lf 31254067))) (node (node (lf 4464137) (lf 33337176160) (lf 4464137) (lf 4464137)) (node (lf 16930540709014) (lf 33855422504) (lf 16930540709014) (lf 16930540709014)) (node (lf 56994505) (lf 58564688) (lf 56994505) (lf 56994505)) (node (lf 17625670865112) (lf 8175856285416508) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 29165431433) (lf 20510) (lf 29165431433) (lf 29165431433)) (node (lf 21998972991536) (lf 32264732744) (lf 21998972991536) (lf 21998972991536)) (node (lf 120515) (lf 16799286225004) (lf 120515) (lf 120515)) (lf 34560402113)) (node (node (lf 14105727497) (lf 47235124) (lf 14105727497) (lf 14105727497)) (node (lf 8177645701663880) (lf 16385202773004) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772907) (lf 6625951021549582) (lf 62772907) (lf 62772907)) (lf 210235)))) (node (node (node (node (lf 99979) (lf 211273) (lf 99979) (lf 99979)) (node (lf 25412586125) (lf 49210) (lf 25412586125) (lf 25412586125)) (node (lf 5984586550283113484) (lf 15352397864974) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 31869737645) (lf 6626913899537428) (lf 31869737645) (lf 31869737645))) (node (node (lf 40705675) (lf 210303) (lf 40705675) (lf 40705675)) (node (lf 24474904210) (lf 25786610718) (lf 24474904210) (lf 24474904210)) (node (lf 6128983214411523140) (lf 15352405205034) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32947153589) (lf 34409052208) (lf 32947153589) (lf 32947153589))) (node (node (lf 14313150027912) (lf 33323806736) (lf 14313150027912) (lf 14313150027912)) (node (lf 25953659565) (lf 8881053681887278) (lf 25953659565) (lf 25953659565)) (node (lf 128735) (lf 16247776401468) (lf 128735) (lf 128735)) (lf 6849877879488034876)) (node (node (lf 25440785) (lf 29736) (lf 25440785) (lf 25440785)) (node (lf 28641168005) (lf 15343537888264) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 11425699351560) (lf 64342725) (lf 64342725)) (lf 197903))) (node (node (node (lf 39131781) (lf 218455) (lf 39131781) (lf 39131781)) (node (lf 14911036967) (lf 52478024) (lf 14911036967) (lf 14911036967)) (node (lf 10622897679) (lf 14525081352212) (lf 10622897679) (lf 10622897679)) (node (lf 34288819887) (lf 8597240898675748) (lf 34288819887) (lf 34288819887))) (node (node (lf 27552717445) (lf 99898) (lf 27552717445) (lf 27552717445)) (node (lf 10844766129644564) (lf 34124382238) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 60999) (lf 31197024304) (lf 60999) (lf 60999)) (node (lf 8883537139837108) (lf 31990537266) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 9714463336047620) (lf 19352548368) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8740691487) (lf 32260014134) (lf 8740691487) (lf 8740691487)) (node (lf 58043085) (lf 16795922131006) (lf 58043085) (lf 58043085)) (lf 9024618898766012)) (node (node (lf 30646815364) (lf 52516936) (lf 30646815364) (lf 30646815364)) (node (lf 8106588688450694) (lf 15972884860936) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8671741968485542) (lf 67178504) (lf 8671741968485542) (lf 8671741968485542)) (lf 208165))) (node (node (node (lf 43851399) (lf 209251) (lf 43851399) (lf 43851399)) (node (lf 32123999911) (lf 55623764) (lf 32123999911) (lf 32123999911)) (node (lf 10892384785) (lf 15972892200996) (lf 10892384785) (lf 10892384785)) (node (lf 34557254377) (lf 25544916006) (lf 34557254377) (lf 34557254377))) (node (node (lf 27829018251) (lf 63014440) (lf 27829018251) (lf 27829018251)) (node (lf 8597930391455892) (lf 25195560) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 126615) (lf 16246163167282) (lf 126615) (lf 126615)) (node (lf 25854794590312) (lf 32798992446) (lf 25854794590312) (lf 25854794590312))) (node (node (lf 14430743) (lf 39895064) (lf 14430743) (lf 14430743)) (node (lf 34275684015) (lf 13769690353728) (lf 34275684015) (lf 34275684015)) (node (lf 54887) (lf 16385220598864) (lf 54887) (lf 54887)) (lf 9024756340341950)) (node (node (lf 30915776134) (lf 45662254) (lf 30915776134) (lf 30915776134)) (node (lf 31325523593) (lf 55384076) (lf 31325523593) (lf 31325523593)) (node (lf 17074703681736) (lf 14312462639116) (lf 17074703681736) (lf 17074703681736)) (lf 197939))) (node (node (node (lf 27017945737) (lf 205173) (lf 27017945737) (lf 27017945737)) (node (lf 8737018385) (lf 24441802782) (lf 8737018385) (lf 8737018385)) (node (lf 32401365649) (lf 15352404156454) (lf 32401365649) (lf 32401365649)) (node (lf 65924851) (lf 8601364872617002) (lf 65924851) (lf 65924851))) (node (node (lf 10884489743) (lf 10464695693328) (lf 10884489743) (lf 10884489743)) (node (lf 8202774059) (lf 14045661927496) (lf 8202774059) (lf 8202774059)) (node (lf 56988313) (lf 61980268) (lf 56988313) (lf 56988313)) (node (lf 32831035) (lf 8387374836385852) (lf 32831035) (lf 32831035))) (node (node (lf 14863981684872) (lf 47737886) (lf 14863981684872) (lf 14863981684872)) (node (lf 34410429628) (lf 8881057708419148) (lf 34410429628) (lf 34410429628)) (node (lf 28627557) (lf 34422236782) (lf 28627557) (lf 28627557)) (lf 17695063011520)) (node (node (lf 10492233332311050) (lf 34138553396) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 54368971) (lf 34418268172) (lf 54368971) (lf 54368971)) (node (lf 121453) (lf 12938336296974) (lf 121453) (lf 121453)) (lf 220475))))) (node (node (node (node (node (lf 5639) (lf 207165) (lf 5639) (lf 5639)) (node (lf 23399061130) (lf 27696602166) (lf 23399061130) (lf 23399061130)) (node (lf 8247326714725514) (lf 15347297571854) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34020383467) (lf 7331287736023054) (lf 34020383467) (lf 34020383467))) (node (node (lf 13764334260868) (lf 215971) (lf 13764334260868) (lf 13764334260868)) (node (lf 20899323727888) (lf 24472742942) (lf 20899323727888) (lf 20899323727888)) (node (lf 16520780026000) (lf 16385209588774) (lf 16520780026000) (lf 16520780026000)) (node (lf 16808995381) (lf 51415088) (lf 16808995381) (lf 16808995381))) (node (node (lf 21242381) (lf 37769232) (lf 21242381) (lf 21242381)) (node (lf 5660817894048293914) (lf 8878854658615342) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 63059) (lf 131283) (lf 63059) (lf 63059)) (node (lf 66451187) (lf 17623373893692) (lf 66451187) (lf 66451187))) (node (node (lf 8140303) (lf 54041630) (lf 8140303) (lf 8140303)) (node (lf 101059) (lf 17345794850900) (lf 101059) (lf 101059)) (node (lf 28625445) (lf 9638992943112) (lf 28625445) (lf 28625445)) (lf 201987))) (node (node (node (lf 9703941) (lf 210255) (lf 9703941) (lf 9703941)) (node (lf 16243074880676) (lf 26893914176) (lf 16243074880676) (lf 16243074880676)) (node (lf 31864494733) (lf 16797520160782) (lf 31864494733) (lf 31864494733)) (node (lf 17074789935) (lf 32787982356) (lf 17074789935) (lf 17074789935))) (node (node (lf 7118946179815563) (lf 219519) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 92725) (lf 33855403038) (lf 92725) (lf 92725)) (node (lf 32939281045) (lf 34418283562) (lf 32939281045) (lf 32939281045)) (node (lf 33484556981) (lf 16793084132400) (lf 33484556981) (lf 33484556981))) (node (node (lf 13381139) (lf 19342572560) (lf 13381139) (lf 13381139)) (node (lf 33873296052) (lf 14592713467956) (lf 33873296052) (lf 33873296052)) (node (lf 128715) (lf 34418292796) (lf 128715) (lf 128715)) (lf 34023009005)) (node (node (lf 22051) (lf 55617576) (lf 22051) (lf 22051)) (node (lf 8036082504795268) (lf 15347295998984) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27577895) (lf 14311925768200) (lf 27577895) (lf 27577895)) (lf 210207))) (node (node (node (lf 51726981) (lf 207763) (lf 51726981) (lf 51726981)) (node (lf 6319525391) (lf 28507678796) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485730830) (lf 16247765915668) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8953355324476622) (lf 67192868) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 73231) (lf 53577292) (lf 73231) (lf 73231)) (node (lf 24340417173) (lf 23369112616) (lf 24340417173) (lf 24340417173)) (node (lf 111303) (lf 32807643184) (lf 111303) (lf 111303)) (node (lf 66974455) (lf 17617465669682) (lf 66974455) (lf 66974455))) (node (node (lf 24333593221) (lf 39866392) (lf 24333593221) (lf 24333593221)) (node (lf 17062196791) (lf 14594320924730) (lf 17062196791) (lf 17062196791)) (node (lf 49759) (lf 16246167885892) (lf 49759) (lf 49759)) (lf 13449173917023294)) (node (node (lf 5298136284355380230) (lf 65099896) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 10890807817) (lf 16795907975176) (lf 10890807817) (lf 10890807817)) (node (lf 33483510503) (lf 8386818101245960) (lf 33483510503) (lf 33483510503)) (lf 208167))) (node (node (node (lf 9808654857) (lf 200045) (lf 9808654857) (lf 9808654857)) (node (lf 32128196263) (lf 122976) (lf 32128196263) (lf 32128196263)) (node (lf 10891858449) (lf 34418280484) (lf 10891858449) (lf 10891858449)) (node (lf 17624595028200) (lf 8386822127777830) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 14179603914374) (lf 32263465012) (lf 14179603914374) (lf 14179603914374)) (node (lf 10915272581735462) (lf 32262619176) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 31765077) (lf 55408700) (lf 31765077) (lf 31765077)) (node (lf 33485089513) (lf 32810002536) (lf 33485089513) (lf 33485089513))) (node (node (lf 48049811) (lf 20416314392) (lf 48049811) (lf 48049811)) (node (lf 17480567057582) (lf 14594324080704) (lf 17480567057582) (lf 17480567057582)) (node (lf 120549) (lf 16386432490600) (lf 120549) (lf 120549)) (lf 34560932593)) (node (node (lf 14103629349) (lf 24474840116) (lf 14103629349) (lf 14103629349)) (node (lf 31325522569) (lf 15349981412364) (lf 31325522569) (lf 31325522569)) (node (lf 32298539) (lf 27954028556) (lf 32298539) (lf 32298539)) (lf 214325)))) (node (node (node (node (lf 71301) (lf 215361) (lf 71301) (lf 71301)) (node (lf 31452649098) (lf 33333768246) (lf 31452649098) (lf 31452649098)) (node (lf 10891856397) (lf 58530830) (lf 10891856397) (lf 10891856397)) (node (lf 34020383461) (lf 6274108103346196) (lf 34020383461) (lf 34020383461))) (node (node (lf 11279883) (lf 201607) (lf 11279883) (lf 11279883)) (node (lf 5516420955310679586) (lf 23379074078) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 109267) (lf 34418281510) (lf 109267) (lf 109267)) (node (lf 6705727369736931380) (lf 64022576) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 10884489737) (lf 24465402896) (lf 10884489737) (lf 10884489737)) (node (lf 8740173365) (lf 13217510224942) (lf 8740173365) (lf 8740173365)) (node (lf 6237280849675981850) (lf 14526165583932) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17488635880682) (lf 8601367556971582) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 8139281) (lf 65073182) (lf 8139281) (lf 8139281)) (node (lf 11428729413) (lf 17350626701408) (lf 11428729413) (lf 11428729413)) (node (lf 62247653) (lf 9776431897608) (lf 62247653) (lf 62247653)) (lf 209815))) (node (node (node (lf 9710085) (lf 221519) (lf 9710085) (lf 9710085)) (node (lf 89647) (lf 50380864) (lf 89647) (lf 89647)) (node (lf 8318658068976836) (lf 15346493835284) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288819947) (lf 11429457447972) (lf 34288819947) (lf 34288819947))) (node (node (lf 18427024513546) (lf 26212318232) (lf 18427024513546) (lf 18427024513546)) (node (lf 7126927893) (lf 32264720414) (lf 7126927893) (lf 7126927893)) (node (lf 8599858840176788) (lf 114224) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34021419701) (lf 16795500060720) (lf 34021419701) (lf 34021419701))) (node (node (lf 47000211) (lf 19352539152) (lf 47000211) (lf 47000211)) (node (lf 8740697655) (lf 17349567641652) (lf 8740697655) (lf 8740697655)) (node (lf 113245) (lf 15352410447934) (lf 113245) (lf 113245)) (lf 34560400061)) (node (node (lf 10280715587439138) (lf 66123816) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 20746823) (lf 55382024) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 25537051656) (lf 64869095) (lf 64869095)) (lf 218399))) (node (node (node (lf 10228231) (lf 217441) (lf 10228231) (lf 10228231)) (node (lf 14910510607) (lf 33876408396) (lf 14910510607) (lf 14910510607)) (node (lf 7825252091006094) (lf 15346766466084) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953285932850350) (lf 6626366559638566) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 10615537167) (lf 123075) (lf 10615537167) (lf 10615537167)) (node (lf 32932981413) (lf 17478134029352) (lf 32932981413) (lf 32932981413)) (node (lf 126675) (lf 58549298) (lf 126675) (lf 126675)) (node (lf 64874167) (lf 27966611516) (lf 64874167) (lf 64874167))) (node (node (lf 12389946041476) (lf 24467500056) (lf 12389946041476) (lf 12389946041476)) (node (lf 8470158879) (lf 17480549957690) (lf 8470158879) (lf 8470158879)) (node (lf 114383) (lf 16795923703876) (lf 114383) (lf 114383)) (lf 34560931567)) (node (node (lf 5299825684776764422) (lf 24473267246) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5911824443228325896) (lf 14519710525452) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32407669449) (lf 6624438924614668) (lf 32407669449) (lf 32407669449)) (lf 204075))) (node (node (node (lf 4758337233298133510) (lf 209261) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 16380782793894) (lf 65134712) (lf 16380782793894) (lf 16380782793894)) (node (lf 32401366733) (lf 55397414) (lf 32401366733) (lf 32401366733)) (node (lf 17624594501840) (lf 16790399770666) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 4464141) (lf 14595960645708) (lf 4464141) (lf 4464141)) (node (lf 25683644055) (lf 27674057768) (lf 25683644055) (lf 25683644055)) (node (lf 25473561) (lf 55412804) (lf 25473561) (lf 25473561)) (node (lf 17625670871272) (lf 67233908) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 6564361) (lf 13214565826584) (lf 6564361) (lf 6564361)) (node (lf 17071677) (lf 16520107300936) (lf 17071677) (lf 17071677)) (node (lf 124647) (lf 34420670056) (lf 124647) (lf 124647)) (lf 34560926401)) (node (node (lf 6587435529) (lf 27427641396) (lf 6587435529) (lf 6587435529)) (node (lf 7614145052117128) (lf 15972885909516) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248619) (lf 8598474628040716) (lf 62248619) (lf 62248619)) (lf 214327)))) (node (node (node (node (lf 75399) (lf 202053) (lf 75399) (lf 75399)) (node (lf 25412589197) (lf 52465722) (lf 25412589197) (lf 25412589197)) (node (lf 14654151181) (lf 15349981936654) (lf 14654151181) (lf 14654151181)) (node (lf 34020383405) (lf 22318959636) (lf 34020383405) (lf 34020383405))) (node (node (lf 40704651) (lf 215421) (lf 40704651) (lf 40704651)) (node (lf 32662973107) (lf 13218583964702) (lf 32662973107) (lf 32662973107)) (node (lf 109141) (lf 15349720840234) (lf 109141) (lf 109141)) (node (lf 33484564149) (lf 15968178829360) (lf 33484564149) (lf 33484564149))) (node (node (lf 28089589385) (lf 28491950096) (lf 28089589385) (lf 28089589385)) (node (lf 21723960603700) (lf 7050091930091566) (lf 21723960603700) (lf 21723960603700)) (node (lf 128733) (lf 15971287879740) (lf 128733) (lf 128733)) (lf 13378667733375036)) (node (node (lf 25443857) (lf 45636648) (lf 25443857) (lf 25443857)) (node (lf 28642218693) (lf 108127) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 5851894024521736) (lf 64346853) (lf 64346853)) (lf 203021))) (node (node (node (lf 39129733) (lf 218453) (lf 39129733) (lf 39129733)) (node (lf 14911036971) (lf 34141699136) (lf 14911036971) (lf 14911036971)) (node (lf 8318657665534092) (lf 29969375252) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32409243343) (lf 12941289087012) (lf 32409243343) (lf 32409243343))) (node (node (lf 27552717451) (lf 51207214) (lf 27552717451) (lf 27552717451)) (node (lf 15719492133) (lf 62963742) (lf 15719492133) (lf 15719492133)) (node (lf 61017) (lf 29981968432) (lf 61017) (lf 61017)) (node (lf 8883537143507124) (lf 25279625266) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 76309) (lf 12526287350800) (lf 76309) (lf 76309)) (node (lf 8740695599) (lf 17479207777334) (lf 8740695599) (lf 8740695599)) (node (lf 24422989) (lf 16247776925758) (lf 24422989) (lf 24422989)) (lf 9024618900871388)) (node (node (lf 30783396517) (lf 47798326) (lf 30783396517) (lf 30783396517)) (node (lf 60661447) (lf 15349980363784) (lf 60661447) (lf 60661447)) (node (lf 62770855) (lf 31711090696) (lf 62770855) (lf 62770855)) (lf 202021))) (node (node (node (lf 43848327) (lf 197987) (lf 43848327) (lf 43848327)) (node (lf 14914706959) (lf 33340059726) (lf 14914706959) (lf 14914706959)) (node (lf 107089) (lf 58542116) (lf 107089) (lf 107089)) (node (lf 34557255401) (lf 34403278886) (lf 34557255401) (lf 34557255401))) (node (node (lf 23526186631) (lf 26894700574) (lf 23526186631) (lf 23526186631)) (node (lf 16792832795812) (lf 17479207775272) (lf 16792832795812) (lf 16792832795812)) (node (lf 114327) (lf 15350796683314) (lf 114327) (lf 114327)) (node (lf 8953906156129462) (lf 67205180) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14592727393412) (lf 27420301336) (lf 14592727393412) (lf 14592727393412)) (node (lf 25954184879) (lf 33885845562) (lf 25954184879) (lf 25954184879)) (node (lf 54885) (lf 15971293122640) (lf 54885) (lf 54885)) (lf 34291441343)) (node (node (lf 31052353159) (lf 27426068526) (lf 31052353159) (lf 31052353159)) (node (lf 31325523653) (lf 28356665356) (lf 31325523653) (lf 31325523653)) (node (lf 16524007557320) (lf 36724748) (lf 16524007557320) (lf 16524007557320)) (lf 201009))) (node (node (node (lf 27017941639) (lf 209263) (lf 27017941639) (lf 27017941639)) (node (lf 8737021481) (lf 34156379256) (lf 8737021481) (lf 8737021481)) (node (lf 32401366673) (lf 15349988228134) (lf 32401366673) (lf 32401366673)) (node (lf 64875251) (lf 17617463572522) (lf 64875251) (lf 64875251))) (node (node (lf 6581132809) (lf 33874049120) (lf 6581132809) (lf 6581132809)) (node (lf 16929599868054) (lf 33885845544) (lf 16929599868054) (lf 16929599868054)) (node (lf 65385173) (lf 60925544) (lf 65385173) (lf 65385173)) (node (lf 17625670340824) (lf 8316593774820412) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 20574709896) (lf 88094) (lf 20574709896) (lf 20574709896)) (node (lf 34544647869) (lf 17074694975560) (lf 34544647869) (lf 34544647869)) (node (lf 124611) (lf 34421712492) (lf 124611) (lf 124611)) (lf 34559353537)) (node (node (lf 87595) (lf 63006772) (lf 87595) (lf 87595)) (node (lf 8177645701662856) (lf 16795909023756) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65918635) (lf 6626088460504078) (lf 65918635) (lf 65918635)) (lf 212283)))) (node (node (node (node (lf 99987) (lf 214345) (lf 99987) (lf 99987)) (node (lf 31859235493) (lf 122938) (lf 31859235493) (lf 31859235493)) (node (lf 27567950477) (lf 15972886433806) (lf 27567950477) (lf 27567950477)) (node (lf 34019318445) (lf 8597238751192084) (lf 34019318445) (lf 34019318445))) (node (node (lf 44899979) (lf 211867) (lf 44899979) (lf 44899979)) (node (lf 32528492723) (lf 26862449694) (lf 32528492723) (lf 32528492723)) (node (lf 6128138514200037396) (lf 15972893773866) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34022484709) (lf 13494536666160) (lf 34022484709) (lf 34022484709))) (node (node (lf 27955371148) (lf 33860679696) (lf 27955371148) (lf 27955371148)) (node (lf 34007775925) (lf 17478134054958) (lf 34007775925) (lf 34007775925)) (node (lf 114331) (lf 16383604743228) (lf 114331) (lf 114331)) (lf 13378666925963324)) (node (node (lf 25461273) (lf 50364456) (lf 25461273) (lf 25461273)) (node (lf 30791801541) (lf 14519709476872) (lf 30791801541) (lf 30791801541)) (node (lf 64342693) (lf 22315813896) (lf 64342693) (lf 64342693)) (lf 202005))) (node (node (node (lf 43326085) (lf 210267) (lf 43326085) (lf 43326085)) (node (lf 8468585999) (lf 63017032) (lf 8468585999) (lf 8468585999)) (node (lf 14918915599) (lf 14525349788692) (lf 14918915599) (lf 14918915599)) (node (lf 32409231023) (lf 25275955236) (lf 32409231023) (lf 32409231023))) (node (node (lf 27560059533) (lf 50364451) (lf 27560059533) (lf 27560059533)) (node (lf 10844766129637396) (lf 33885845534) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 60951) (lf 31730751536) (lf 60951) (lf 60951)) (node (lf 33354359) (lf 32795846706) (lf 33354359) (lf 33354359))) (node (node (lf 9716666118187524) (lf 17474107503632) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 17062723119) (lf 17066889363510) (lf 17062723119) (lf 17062723119)) (node (lf 66435797) (lf 34418293822) (lf 66435797) (lf 66435797)) (lf 8918858818762940)) (node (node (lf 30648912516) (lf 53565516) (lf 30648912516) (lf 30648912516)) (node (lf 102985) (lf 16246152157192) (lf 102985) (lf 102985)) (node (lf 119401) (lf 6697968228399112) (lf 119401) (lf 119401)) (lf 197927))) (node (node (node (lf 52240007) (lf 199017) (lf 52240007) (lf 52240007)) (node (lf 25681548943) (lf 63023188) (lf 25681548943) (lf 25681548943)) (node (lf 13040393801) (lf 16246159497252) (lf 13040393801) (lf 13040393801)) (node (lf 32408720081) (lf 27960844326) (lf 32408720081) (lf 32408720081))) (node (node (lf 27829018247) (lf 34142485544) (lf 27829018247) (lf 27829018247)) (node (lf 16792832788628) (lf 62944296) (lf 16792832788628) (lf 16792832788628)) (node (lf 8670640303869078) (lf 16247773780018) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 25854794590296) (lf 67206206) (lf 25854794590296) (lf 25854794590296))) (node (node (lf 14433815) (lf 62992408) (lf 14433815) (lf 14433815)) (node (lf 25819966638) (lf 16519568330816) (lf 25819966638) (lf 25819966638)) (node (lf 58987) (lf 34415157328) (lf 58987) (lf 58987)) (lf 9024756338244798)) (node (node (lf 30917873286) (lf 63003694) (lf 30917873286) (lf 30917873286)) (node (lf 31327621829) (lf 58529804) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 16786373238796) (lf 120427) (lf 120427)) (lf 199987))) (node (node (node (lf 10464723799172) (lf 203659) (lf 10464723799172) (lf 10464723799172)) (node (lf 10700453750263824) (lf 27669319710) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 32401363601) (lf 15971282112550) (lf 32401363601) (lf 32401363601)) (node (lf 65922739) (lf 46687280) (lf 65922739) (lf 65922739))) (node (node (lf 4463113) (lf 10464703033360) (lf 4463113) (lf 4463113)) (node (lf 16524801579) (lf 14595954616396) (lf 16524801579) (lf 16524801579)) (node (lf 65385113) (lf 62498414) (lf 65385113) (lf 65385113)) (node (lf 33355379) (lf 17618542037052) (lf 33355379) (lf 33355379))) (node (node (lf 29031214216) (lf 29726) (lf 29031214216) (lf 29031214216)) (node (lf 34410429628) (lf 32265781324) (lf 34410429628) (lf 34410429628)) (node (lf 27576901) (lf 34422242926) (lf 27576901) (lf 27576901)) (lf 17695063007424)) (node (node (lf 10492234942923786) (lf 47739958) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 61709003) (lf 14519711049742) (lf 61709003) (lf 61709003)) (node (lf 25030561158244) (lf 13075775774734) (lf 25030561158244) (lf 25030561158244)) (lf 198973))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20807a845c7de844c9b60bc506f429906d413d13e413610f1a8a0e9842caa2842604b247a049254c91e2545faf2479fad842cece31e8ebd841ca8230a8e6d840cd922e38dd983fca8239b60fb2a88eca3638eb9812cd4281260f73b88cd583ccae201060ef13b838a72a606b2478a7e81a60eb0e285d5839c8e61f160e330a8a8239f60df247a069449cdbe179c5e644960db18a9d05835e0aa36f429b0a6828a01060d30a18041833cd322bc45e744a9105178c5e226e85e5832cdfa343a0c71898e311becede1be60c38168db581dcda681d60bf0b2a0bb27c82f581dcaa23b4a07582dc91a342894182cc9f280a60af03e9e6582ade5e44160a703c80e601060a33ba8705827cd1636f609b35f9fe1825c5d2824c60e3f6a08f44a8fed822cdf67fc4fd744f8fd57c9df263f560877ff910141cd13e41c8981820cd9a3688af1256c9f22565023409902143cd14a416d0f2416607f30aa07b23e886981dce0a3ae60733609e3981bc63e1c1606b0a58959819c12e01060633838e75817c8ee229605b25e87a1815cd9637860532e68af23038e1239b604f2ca8375812ca7e25660470a080413d8d0263d860431748fdf4438fdd3d2d10e3d2603f3648d8a2bc5fc37f0913943dd0fe43d603b31d889980dce1a3858af180cc9263858d017aac91e7aa602f1279d3580ac91e29e8959809c91e25649531cb8951808c91e25450a342990a1043c25e14e410b042801a0435fd72e69fd5807cc823218af1806cd2e3538af1805cdfa1888e31804cc5e31a8af1803c9fe0bd600b27f9fd13f9d0263f9600727d8ba637a50677f79065800d0927ffd13e44e5ffb2a08c2a39e5ff72a58d8619d8e8d7fcca9636186a63a35fef36186767f85feb44a912541ad06a38c910e44b457b14585797f9d10e41a5fe32a58df67ee8e8e4499fdf44a91413d1d06644a8f457f6cb5a3ad5e5b79691257f5cd8e2a88b8e2bc8e1a3178eb57f4c2ca0bd5fcf2478d4a2f98af17f2cd2634f8af13d7d0a63d75fc742890a64455fc344f90157efc2ca36985e97eecdf638c5fb73638d527ecc9ee378436301983617ebca7a1cb89552ddcb762dc89bd7eacada7e9c0ae0ee5fa326d87dd7e7cb1e2ea47af2c987ae2ec5f9b3da911e3eb85057e5cb6e0ed5f9302e83b17e3cbde04c84361064c473998b2e3115f8b27f82f97e1c9ba0be4f972f2849e04783f93dfc0a212383463df83962aa8aba0d79f7a7df4f7f0d18f7e3e0911a4478f663e5835e2ab9f7d402d0ea4025f8309785967a35f7f047848e0fe5f7b3ef8f6540cd08e40c5f777b88f657dcc7661fa5f6f4bd929a7dac3264fa5f672158a597d8cb5e2bc5f5f1da80417d6c70a24d87253dbc34604783f23e690fe3db83657d0c46a0479f417d5cada2b983c200b854978dcbca78d5f5300a80360f08ade1525f4f0d18b1615b835d7d2cbc22ff5f4704581e20555f430d183f17cfc9ea26f5f3b2c88bad7cdc08a25382ad79bc08a79b5f3333d853d37bceaa3be4ddf377899237b5f2f0d385f61b69eb9437cb0a4375f2b2b985457c9d13e4405f233e68f123d35f1f08284fd7c6cbea1045eeb2c18e267ba47571c3885a1d55f171c28b1224d87293eed11a3ee5f13293886942bcfc243f8f993a0cbc22d28bfe2b190ca44690ad39cce7228b8e813e4c0527c34f0b3e48f0a3ca9f0f08281557c2c70e1d55f0703189bd7c0cb5a2eb50fb43a90f93c5d0d63c5900a18d5eff20481857bacbfe1409eea4335efb2f79ef70de801e1065ef301f843a0dc50df2f1834e046882a4375eef02e83b97bad11e3eb5ee704f8c997a2c3b20ed802a2b6841d437de8a0fe4f1f3c790dd7b8d11a3df5edf0238b420df4f872d68dd22ea4f133c48f8542ecac63c790b97b6cb3e0e05ed72f183f57b4c6e61405ecf1409ecb3df911a3ea5ec73968dd235a5ec33e09ebf4478f953f1cf163f15ebb046862e0fc8fbe3ff5eb73ef8f297acc70e0238b421d35eaf1c3808e2d087517aac9ee2574fbf4468f9121ccf824478fbd219c87228a88657a9d0da3ccd08e3cc5ea33cb902f43f902d7a7c08e2d083797a6d0d27a5d0fe3db5e932c3805e0d95e8f33d854542dcf1242d8ac57a2cc023e4911a4325e872d28b853d3c34e028848e0e541cf44f8f4d072c1ca00a81cd7a0ccf61648d7179fc09e2d3839579ec14a2965e7704f9e732f7841d793cb6e2f58c9d410d10a443901d2eed0f24104bb72ee8aca2ed47c72a79e4d1ebc7c61eb89bd65bcbea32457cb65b996a26f47ef5f297ce26f47e31fb898e1f85e6f1c3894e2ce87552f9cbe62f88a5979ac9fa0be5e6727e82fd798d096797d12a4195e5b44a9095795c7f620d5e530a582f9236ca9e1d887fa236889d793c7622295e4b1fe885d326cbea1074c973268ada3255e4736986c90c0c9fe0bf42ef0c089960bb5e432f18bfd78fcc1630d8af178ec51617441372798dbd04bc12e04d8a5978dc34e12685f60fd5e33097854178bc3460d85e2b01e8185) (ReplayFast.packedGroup 6 0x8becd0e869cdf68698e8d8bdcdbe8bcdfc62a95153047846a0fc4fe73f9915141bc9ce3428a728844fd341b8fd18bbc68e81c457b18985798bae0867f75127449a0c9810cd8681091458b9debe3eb62e31d888e61fa62df31e8ec18b6cc2a79262d731e8ebd8b4cd968af513b44e90910acca8230a885d0a9c2b200882a58b3cd0a36f620b2c78e71223e20a22362cb38186963a362c733d8d7157ec8d223595f98b0c71629662bf3bba0058aecc7622662b7346a0c58acc71e77c4d4f3658eda84b86b237a8eba3b08d4e2d6a0358abcb5a2c88af18aae0363ad62a735f8dbd8a8cb2e8a7cbd62bc612f3b6a12d831cdfa831629b1aca0363ae629740b87218a4c3de748503740d8f798a3e0268088e6e0a4a28b2cc874d8a1c77a26f62834488e2989fc93a82a8db589ecdfa41e62773c3911589cc2be8228d86260914589bcade35a626b2ce87453fec60e3fe9135899ccf235a62630b18101897c0ca0bf625b1d88899895c2ca0bf625303e82ed866cc1e866624f1fd90797e1c9927e1624b0208749891ca5221a62431d79f49875ca6227188ca1c7a1d588fc1b2010623b1d48b3221a60533b8a05188dcb8284f5e4b2379e49830cb8283062333b5a22f3638de988aceca382a2273638eb5844c98e84461cb361a1c9888cb427c2621f26e82fd427d05a427621b362853d885c71a24f4c833218c827f248371c68835884e0d625061e7239a1e5883ca7209c8d1a250620b4168f59881e15a296620301d806a21961ff367852e34061fb2bca1f72018c6222647871e18db5864c2ce86461f38208eb587bce0687acd7e3a361e71d8889d878c75e22161df01d87497a4c2d27a45e637988939876d0f2220605f2988d1681761d724f9e5e874d0962a961cf35fa1cb37d8e8d871c0ca1e761c326091463a6619314a8269862cb3a1d34e3b3418bfa38e4d7b82a893935bcd7a2b48d6d85cc7f6221616b2c09e2d843ca62342a05f2a99e62250603b3698eb97f5cb261d35fcf34281357dfc08e2d0838134ccd323ad5f4b1fd8881005c0163cb5f2f3658de57b5c06e01d89557aec2d202cc0b226f473f1cfa0217a4c2ce0105e7f34a9fcd44fc9f28624d2f27f8d2d44aca6a85a4f6f11a8f6d447c34e7ae511b27ea171443cd86843510b3b59fd543fc4667cb50ef15ca19143ac8e680e50e32a7a05d0d8cb1a0d850cf2be9f49431c34a7df50b30f69e7d429c34e7b550270d19e910e3c34a0e345230d48521147c35214745270d48525146c35214643970d283950e7c34a0e743930d283910fec34e0fe43f30d383f10ffc34e0ff43f70d383f51c8c70a1c847271c287251cac70a1ca435f0d1835d0d9c3460d948872a48885250c91a250493b24689392a9ca8e2a94e8f2a58e8d0c6ca9a0c64e932a58e913a2ca963a24e9b2a58e99223ca9222348832a48881222ca92222435b0d183593fed0263fe507f429907d3c3d0a63c3401743f80153cfd0fe3cf4ac74478ac5400d11e4004f6b4478f69423d11e43349834438981422d10e4424fcf4438fcd41dd12a41d504b44a904941ed13e41e4feb44f8fe9404d01243b508740490c540dd01240d4f274238f253d0d0ea3d0508344690e13ced11a3ce4ac742c8ac5287d086287507f4228a1d41ed07e28750774208a1d260d0762604f0f41e8981005cf0e005439b0d283997b1cb227b1495327a8a7a2544e972a58e9504dcd8204d5fdb2a89fd9851c9fe851610b382a1097c5c0627c54f970d38f957a0cb3e7a047471c387451d4c70e1d44d032498d0109ac92a09a49632478961255c91e255495f247895d203c716203474b1c387491d3c70e1d3489f2a7889d1dec7121de48a32a788a1226ca9e22648a72a788a522aca9e22a4ec72a88ec53adcaa23ad4ebf2a88ebd86fc2ca0c04ebb2a88eb93b0caa23b060fb382a0f981dc6b281d6033366a031840c2c20bc60533788dde8408d8a81461bb27d8ba637961b71d989bd86cc71e1e761af1d888ea1fa61ab1fe8869869e08636f61a329a8df635fa169867c2ba1755fdb3689fd934ccd5634ca011866cc0e820619726e82f5864c57671f618f8238f51862c2f60bf8286829618724d9989860cb2a2eb617f0b282f934bcd8e3788dea34b9fd585ec7e21f78b222d88ba985dc0fa1f7617323f80fa0bc89b61fa616b276a16985bcd8236f616b4498e31859d10636d61630a5a0bd857c8be84e504341086e97f0dfc21ba615b3848e0e2bc503f443903d855cc1e3038af1854cd36356a011853cdc6440913b44f8a9644e8e8d3f0d0fe3f0614b3518de17f7ce062a5868e3618e8d3fbdfde3fb61473658de9850caa231d8eb63af89b236986be06da05d84fcd82371606b27ca06940ed04e40e417b05e804124fc91a24f613b1d787a1812c9ee812613737a8b6226f61333b2a12f3638de184acfde1754f1b005908e3c6606b357a069849cb1e2bc495b2478a7e256612303ea11f23f824180ec76280e611b27e80fa091824204a818a)) (q (ReplayFast.packedGroup 6 0x253a1c16a4da926b257c765795d64b8854e5f1844a9119ed23ec9e965f5c35a5f5835d911c45e11e84865e99d4e5e657d72c597f22c097de2c697d6013805e5cca4465e8646b02884aa90d64672a886c9918e46266184ce13598d63df9811918c45e2f28f960fe981200384ca917e436635645b02b8041915c3264ee64535e9979a028838d913c68a58a644b11783920e38b5602899861319811563caa2563959e1a694f56a4d7826239aea6a4a447253a3f9910de960d7643b2d68a9e2a88bd63288c8d90dcb560e5630b2a8a3098f7cc1a2bc5eeb30b8f016cccef23888635671ca9e2a88bea2db8c9d577ca9e2a88bea2d68c9d575d2e262b52632a795de22e95d5495d25630c9261565cd528f741972a794f606595955f9c59217a525f4218f8d496c0a607152572a7925e49688b649552e362492e228e89ae288898a7ba861a0bd85a667197aa5fc842a5f98e7e6cc5eeb26b898a7ba82f54b8c9ae26292e26bd9eeb16697c6671c9ae26293524ba916a0c9832e4a3920e0bf828205aa0a54b8d33a17e92e22f2995e1b9846e7c585a616399c67baa4357c5c9ae2629af70bd98934d4984f4ba83264a352e365792e24d498170cb92e94b8c6e6143a43a91084424cf861a1c186f23ec902e0db836a483816a05f933a26b8a2226285fa605858e16482f68099f0a613822a4b89aba6b898926bd9a9a2069f15613ca3a288861a39f98426139b33389935d4b8ca9e2698aa2262822a08984d61f78c963bb92e24d093524d2934e6cc9345605ca9e26a89ae60599c2135a2fe07480ba17b64431b9933e18683ee11597ea5e6a43f2a78aa21bc87061358ca6325643b3ea8fbe3ec8f121b9933e1868a9e2a8846a04783fa0fc8aba2f185fa3d3a4361bca43a11097ea5e984ce793643b6b8990a13385da8bf640f90384fd90dd7b611099bd90ccb6e7bb5e1f0158359753ca9e7535d6b1178a9e119847e651984a753c13e02e81d173ed9f265783e262b5cf327f8de9737dcf27539cde1269d6973cdcfa787846e73c5cfb119848273e45cf4bb92920c99385172c5ce25f85c990bc3e20f99b4590ac13e12d8415909c04e78b5e9b2c3a41a7a68c01908cb4a907cb028d7a41b0159e2d905c7c27ac64132f2846e141a40f8b983f97b2c0a22d384761419eca0e54aab2aa8aba300640b04684620fe5c379029c3615a9c71902c5561549c21852cee685256f73138e915bbc75e22f8885477d1de01056e727689d65bb56df5b996de22f96f55b9c8b623296e5901cbd6310640327b8a7e350a0218ffcc6e1db8899881ca8288163fb1f38b2601d87518f7c9fe0a5a02a8f7895d8fdc0fa44682f22e789b67c287dd376cb1e2cb8dd98fcc9d622f8aa504ec25a04e80418fbc9d68faca6a2a94e832be8e818f9c8ee3344dc33608b823704883452914e41690a2220896a2a963e327c80f20a482f1104c412107813211663df36582ca37982fa8f6c0762c987ce1d3418b109807e06263d70e286a272e63d3534a3b78ed931d874c38a7305c5f7219b6a0f29cc16ceca7e2a09f096ccc8ca8745b2f6cc83e20f583ea6cb5b336cc83e60f39b396ccdc5e6cc63cf01b810571bc3ce0f59c6d8f2cca27e763c701c927b2cd8379493c32e4bb51ff49e91fe0ce832649343772cf83758f0c4ba7c662f38bc8dc58efc38a73263bb488832e4bf5c5f0f69c5d8edc3264b063b3507944214593f18ebc0360ab63ab3b487018e9e0220ab63a375f9c3615d9c718e7cb360dd639b01e82ad355ca7e3078d5639b63973af8ec2368a0358e4ca662a9638f29988ca2a94a0b28289818e2c1320616387021808e255619b39ea19a39d638378f8e798dfe026808825e022829d8dec17e1156377856a2658dcc80a0105faf27a9fad876c07a02089553a6cc4e1d787f68768e99866ce0a8668d318dbe0823b0636b06981ae010636737e8e318d8c8e631d8cd98d7cb8a8d6d0863de61d31c78a62795904a874635738191398d4c99626d87e54b3c3264bd51ff4b3832e47f634f0cb91f58d2cae635c634735f9b058d0c2be8bbdfde3f9a2ed8cfc8fe091633b0c1862637ea0918cdc68a0afa0720c18fe23d783198ccca8230f8e79224c892242632f01a8185222c7f62226093145868a824a0718cac2ba0ad92f98c9cd8235f942589de27637163231169e7611260730afa071761c5161a28626761488f067888e0c660731a2a071449ca6a449440f131840d3f4de963cb457b3f485798c7cd8235f9689449cd0e449631b343a317189a1a1593cd0e342964d8c3cade35c630b8c2a30e8c4c6aa1a595298c3d5121a696118c2e3061a386a654563071a786861a895518c0cc2e113620b0638319870c08a7c2570b06d82411f4c75e87047b71f487b626f4b5f2d88b5e26f52e729889414b8d70a4b989da27989e24b8570b27189d227292e14b9d2e627797094b6cb22882513b44e8aa549ed54a4b6831e49e62ff2a886d16c1ca628845af36bc8e266c1493f1c7893d) (ReplayFast.packedGroup 6 0x91185951b3c4fe49697de14195de07b84c65e644ff2a8845e67186ca5e984725f340d757592e21538a9e2a8995e03586ce013835a3d98f763de8f6a7b88fbe3c990863eb84fe213845a5fa8bde90e97de2c0925a1178c963278caa2d1885a5f6484f4b895d665780d61b3854e013835a3d99ee23ef8f763c98f6a3eb84fe2a78132165845e21381d607b81ca3269849213d95e03586ce15395d6013835a3d99ee23da8fae4b88fbe3dd8f2613f859640c884d0e6c09e0e6485b1e58b89213d95e03586ce15395d6013835a3da8fae69086e614344ff0138346113844a216925613f8aba90e884e14181ee60f90b2602484f1418a9e075821e07284d62138caa1409a5e1b69a29213ca9e04a81c60258bd62a88c8e2d1839663e884e2244abb2a89a42643809e0e383961708aba0fd85f64989a7513fca9e5b8812a02e81c607481d613484ca13f9a421b69a755b8caa25b89a4261281ee7d084fe17e85f61b599c269d85da1b156e32a78aa22f58b6e3238caa14181ee0879839495ca9e2a8992e651a43a64f90b26349e4e13384d264c980e1b681ee13f485b2a7845e495812a07481ca02581d603482da62446cf035995e57592e21538a9e1b3844e112885a117925604a8a8a074974e02e84625d252571178a9e2a88c5a79392566038462602525711a84766344c5b651846a612485b2169946690978a2a2984a0478c5a07586e613fa40e3ec8aae9104c5b2a2984a3df990e01a8aa23169ace2c0835e3d98f6a3ef8fae7d085fa17d99c269d85da4984c5b02b81021f59aba07e92552a2ca9e2a2485b2a7a43a216993e5de8c5a2a2983d316e43a68c8a9e2a88f7e6409e4e1338c5a6998faa17d8fbe7d0485b2a78aa22c0835e3d98f6a3ef8fae216974e5d996e25ce8f7e7d0974a17d9e4e133976d5b8ca9e14085061b681d65db84d6072485b2a796e22168a8b04a8a89216cb020d78f6a3eb885a14056e32a7884e32a8232242485b2c0835e3da8fae2164c5b2f58a9e2a89e4e1348b6e3238caa140885b31685051b3c0d665795d615386ce10d97ea5cca43a5f78b020d78f667b8885a496d25a5e984ba671525b2a78b4e0e58096028979a04f84c6074485b2a78aa21179e4e5e984765e6813e23046cf035995e57592e2153845a2168f6a3eb86ce680903304c845e32648cf2a788c302981d1216c35e4968b0e68e46cf140854e2a78aa21b586e221686e668e9a426868b0e2fa99c632786ce0d798ea2d185c23d99ee20e4485b1b886e669084c268640d765795d61538a9e5f1a472035843604c885a233988614088c207281c612f80a65db86da5d948c315395d665797c691c80d610d885a233850223090321b896e263a84b268656e35bc86e607d84fd40cd0325b89f7649656f360284b214086da60b56e33128aa20e18b560e484ea17092631b186d614048c3575995e5f1854e91c80d610d885a23388c214086e640c525b0d183620d6835e7d3805e2c090472c39a9140cda3a6098b0e91a9f760d74c5b1b9982607e9a29230d5d665797c6153a472035843621688ce140850665780d607d88c12bdc6da67448cf04c854e117847a12188c2233973a610806a2c38bc2143835e0758f7a3c79efe30048cf2a781ca75382265d2485b10d854e91c8a9e216845e11e848623088ce07281d614348cf013835a3de8f1e2a798422c38bc21438c0261581d62338812241890a1df8cc68d7983d230c8c275386e663a48cf2a781d608781ca60e485b153a472165c21614141232a7988624140d715395d665797c691c92e2113a46e1658f663dd9ee23ef908240c8f262168af60198122035a46e2a788ce14181d607b821e60e812a071809602ea43663e4b532f283f9233d88631640d70328a9e269898a1df87de1f9884e32f890a075822a13f80d602688c31b99825048caf60198b1a2fea47204888ce1c888ce91b8a9e14181d63168b5223088d65c18c325bc4c5b2a7884e2414b532a78b51233e46e2a7881214181d624188ce2d4d93a5dd8bca3e583fa60e811249648cf2a788d222e88ce5b84a8b0899259048caf61df87261c8891a29b881291b992a2f28f960fd83fa04981222a28506498883a411904e41e8e063168c522d48885498c8d24984af75d08bca64d485b165854e020885a2cc874e1dfa35e2bd4597153835a165835d2bde46e2cc8082216874e2bd8bca3d98fbe0fe8112061988707585052bdd93e6218af58d7cb022d2a35e0d7646f2a7845e11b847a1219ad7634980e688c0ba04a81d1621c7be64e821e141579307581855d0ca9e64d9a2211b8f960fe9e3660d81120039a5690d98f602e84ca0744af75d387ce64f45972c58b022c68ab22ab8af61538046001800a013805e91b846e0fe8f9a3f0974268898826a8859666b85fa1495743216874e5d09e6e6b5a3da5e457435d087ce62164730d18fb23ea9e963ef83620d6835e001804e0178af62ab8b022c58b0e6a4843691b846e0fe646f64d9866652885a))) (q (q (ReplayFast.packedGroup 6 0x5d8550b4e983324bc45970148595316c05e53e995e31698e2542959a121846a68099c664a550b6748a9e2a8858e169999e6828e2667e842a793992a5429a01316d95e674805e53e83d60f48476566858e1698c5a56bda0a38999f9566c9ae26282f6566a4564bc559b4a58a9e4ac819e4a2558f6428e266454c5b0638a9e26a8aa226b842a110a2fe17b9e4e316958e5d5819a66d558f121818e07d93a248585fa08f993e32f93bd316d9c26518c5a53f550b12794ff17e93a153edcfa62b995e0f183de638819a5d852e302b83b1498c5fa44750b38b98509066c0ae065cb660ee41136bc9a4d035c0d6044989e0f89901044c3d60f198b9035d8a665e83ce635405f42c805e6078a9e4ba932e0679349017d356035805e054819a42c819626b898a62482fe233811204f8456329995e64aa412680419b13f80d61c141972a781d606581ca0829811065c19a065525b2a78aa257c959a31395e1495d256542869e56b52571aa86a253e419b2a7819a06494fd42cc05e42c995e0548a3e28d89ae26298927c5820a0bf82824839046069814d42cc40201789ae26298927c582fe0a0995e082904745aa0a64835033288898a16385928094fd33748d652bdc77e24044a72bd995d048cfd20488482129412304899653f4d84a69d847e6614f3b4c583424824c8f0ca833248c46771a0867619a9529216cfd205545973cc815513fd33e4ba84af0cc9351071caa21b289aa2a889ae1b184ca17b41a32a8961e546869a58d40d703589ae262859a6bd40d762b80d6153805e7878f6a3eb835618e8152114995e07184fd035c0d6153805e7878f663ce9ee218e859612b885a6618c8e6598c9e63581a26048f7f12d9d4d068c11602681da0c581a1327c09e90d4c8f2a886ca1b184b2170a44a635485b2a8885a65984c21b2485b12b8aa256384c612e9812635811602681da068a44a1a986721a2969d12bca9e2a8845e1b299668c184a66618bea32799c62d1839a63544a711784ae129981275398d5165c0d6153805e7878f6a3eb863a2a882027e6845e1b2845e1438aba0489a7632695de671813e69998ee7b2982d048c45e121847a60b9d4e63b40d7153805e7878f6a3eb835618e81521658bfa2168452323812204481160358aa211786ca2338c9a60b84826124c8f3da8fae323820a3df9f9a5db845e1208c9a5e24f7f2a886ca1178505323caa204f84025ce820a1b28f7e5db412301781520d585962fe863a015854e7878f763cc84522168f6a3eb8aa232384021b28162204882620a820a40c8f7e6979a561f081213dfc47e14141232a8863a10086ca2a78122240847e695a3da3df503304f8a9e60e98368f687c23df8901323c54e7878f763cc8056058854e7878f6a3eb8a222628812209882a3239a861c3a3da01d9ab240c877e1d2874e2b38b3a107a026117829a14180a6078983940ce4229079aba2d38c9a12e98f9323c82a2048c8e1df87d61f09a8a908a41e6a68b4e32684ba63d4c8f2a78aa2048890611781d608b86ca326850e2ae982e1219a75216c05e015854e7878f763cc85962168f667b88a9e26989aa26b898a5d499223238162204882620a99765f287c224181d60554f7f191863a2a789aa2a8898a007840a100874e2b28b3a3278cce3798ef9323c112003811660488ce11784c612da45e661485b2fe835605483ee114484f1a4869655647ef2db83b9165c59665746cf66084326484597153805e7878f6a3eb835618e815207184fe114820a3da8fae1659ae21418aa211786ca6719a6e11c9909165caa2141845e12086ca69b44ff2a8843208284fe651850611784821b2993113fc5062a78aa211786ca793993211c98d1071c54e0179e1e3da8fae07184fe11980d513fc1520d583ee114811a7878f6a3eb820a9048a9e2a89a76141845e1189e4e63b41c7017854e7878f6a3eb863a2a886ca11780d70828505017c54e2a895d6035863a16584fe111842e0178f667b88fbe1fb86ce07197826509a6e2a286ca6108f7e3e5990a1339ae11b3d9221b39965071c4460178f6a3eb8f7a3c78f663ef842e216884e2f183fa04781122c3850630081d62048186006806a0719739213d74e2a2850607d980d1fbc54e0178f6a3eb87ee323884d017c3460d8835a0d7805e2c08b16411484f5d499826488a8a2c38bc6604835e7de884d1fbc85a5d499222a2849660444ff5ec97d63d98f6a7b88fae1fb97aa40c97ce323a44613f97e940ccaa21b286c611784be12c85c291447ef5ec89a626a8aa226b898a40c87ee1b2845e14085060ca83424c550331198c8f1b88501071ca9e0448006071835a0759f99213c49604783f9165c59665746cf2a8a4621b2459715395d6013835a3da8fae3d99ee2035863a1b3884e165885b2a78aa211786ca216846611f84726b54abb2a8889319f867a1989551216c45e2a7993211a846260b9a2263b484f26989aa2a889ae26297aa085850611784661b287ed1b3c42e1b397ea) (ReplayFast.packedGroup 6 0x403812228f8a362a8836a58683a212c84ca5a785a610e8efa51a8112110814e577828246180415cec1c66764eff058900e071961a3bf99d9586c162403805e26b898a5ce96193bfc36e0488a3a26a898a0e983a212c84ca133974a378a1fe4618a3a28d8aa22bc8bf63049e3e3bf574b0da8a3e28e8a36169a192461a01a0108bf6110814d5d1c1620718122017854e73e90ae5cc99da12c84ca176844a11385ae2cb8dd235498ce16a807a1d599e23dbcb1a01999d264a981e66785fa3db57430c89315477c43a477485b21683655cec9aa26b90ae16385ed5cccaa21b199d95bcd8e20f599f15a7c9ae262961b0bd95df4c095d7517959b0c992a50eacae20ea8041563c06a02b80fe0ef816a83c54ff90e84a613894332d983bd477caa23be9995403d9d21b9995d129c0ae02984e1071c16212981c510eca3a2a88a2239d9eea39f41c74c0843a2a8946d058caa218e816207193021b3d46e10ec69a50a41c71b8995d058caa218e99da1b18122017854e05881c610e98a65ec844610b99826488b0e1b390ae17084ca13385da604998647799551b3c1c65ec842e648844666081626298aa218e86c6048854e403998e13284ce1689812661986e50c8f9510ed9da0718aa218e86c6048854e1b3843a40384ca12c84ce64a9a0a5ef981e68085a21118f9661d99fa50ccf9a7a5902510ec05e0588aa218e86c6048854e10e8b1617084ca12c84ce176992a667981e68091df3398f963e69e963f0836600285211b3d9da05898ad071c1622a8863a1b185c204881c6477900e13284b213385da1b39432632980662898c21688f966178fa20148f327d1543315380566679a0a6079a0264a85a23e5943261d46cf15398a6655998e1b3981266180561688f9661b94333e6824a7a58fc20d98ab214851df0588122017854e42b84ca12c84ce62b80562c5836664a981e6808f663ef8f9542bd95e10ed8e20f198ad071c1520588aa218e86c619181220178a3626a89ae288898a2fe845210184b2035900e34181c637885ee3bf85863318ba62e6a02621a874610e882620a9a85403c9aa26b85ee1629a0910ec0d628e89aa2a8898a341a1fe0718de23bf8b8e2e6918e2bc41c72a88efa63399960f1991d058caa218e86c61708122117854e28f8a3626a89ae0da842210f8582167859a10e85ee071826a13383a205380421c38a22262a02605897f26529aea4379aa1058ca2228d886e28f814e26b826a058986665097aa64d893620a91dd058d0ae05897b65e897ea403979942bd9be6b8988e610900f339824a3e590ae14841630468bc60fe8f9a3e88fc23cc900e016882a058500f66b9882339824a14850032d98abb02b83bd126cbc60fe41232a8812218e86ca2ae849a6764abb2a8812218e86ca4e98aba676449b2ae849a1aa869654e449b2a8955a1a4969d048c49a048995e40099da11c98e21209f9675a5003048a2fd3dfc3264af449b048a2fe04895d667641a302b81c9048c1a212681221c185f63ba88cf4c692be0c994cd17dd2c64c88326535449b12689aa26b898a17d85ee16382f517dc1a265799d2126836a04889ae26285f63df82fe0bd80ae16982820ee8ae22db804268084862334c5b1428fae4008635233ca3e28e8a3628881f6485816a053842a39f93c5068caa21b281a2676449b53e805d068caa22ae8c5a21381a1125cf3240341236578a9e2a899d20488c96125849a3df88ce638847a68048cf67481224ef449b2a78aa267481223258e223bf96f29199afe69f994e12686da0684123125981e657805e12581223df9432072805e035836e26989aa2a889ae2a288ce00e813e1158c121bca43e2de8af253f8a3a2a8a1fe1b454330489432657805e12581223df9a1232e959a682958e38983d25e0559b01795de26a89ae16485ee8bf86f153fc59217b86d150cca8a233813e1158cba1c14f7f2a78aa253f98123df80ba7bb99220ec8b6e66186f2176995617e94324e88c4e51254ff60785f73df80ba7bb83b22db86f2176992a680999e11b94fd072d73a5669779048c05e0728122919995e5bc85f658697327bb8b662db8cda08b97421b681a21209d695d0d76e0fa9a65586da7e1b6847206845f7048a4665bc995e388805e2a88efa5d097320f5961a2a2845632e9a6617d993d5d0c9aa26b898a02e9eee0ec8b6673e97e6379573b0fa99f15ccd8d217d98ed5bcd95e048805e3df813e23396e3638961b0f4976117dc5f6316d61a2aecaba316561b2a881a254e95e31aa969d577d5de0f183d25d155df5d283de62741231258121072c4962a781ca048e466604982e1b695de068847204899c660255df60b980e11981a1542cbc23004c5b2a88c5a58a86825454c5b2a884a3199866a548449731684a2125950a12986f206855d72a8a30a548a44e586550b31699d9125c49611f846a64c4497659849664844a3316818e542812267184a263b847e63544a31288476659550b31693ba1bc9509566c3ea)) (q (ReplayFast.packedGroup 6 0x8f2418b04c818943ac9d288343632a890e90d1c3460d85763381866a87a48a722988a21dca371366cda2366a0368048ebd5d5c91e7cf5753342974f83589395d2dda66f1882a76657473518e715ceceee1c157332b88ad62ec961a2ea506b34690695c8c9c629c8d0a41ad06a250571b4509fea38a56f318e87055b8cd8e3b69cf15acceda5a9c6b61c0554f23d954d5a7ce1e296568b27fa12d5a0c2e626f566b35fa355586c8fe55355af1c3871227e87e5563e3527995157466832e455558746683264565583190870555dc8fa0ac556b104844d559caa2248871249ccda649c42b31c387160ac554f1c3871203e89fa1f7529323b929154dc8b28ac54ff27ea3f54a4c7161c4a2b949fcc2e1918e7149ec9fe248871236592730b289bd498c6b27ef520306a880a22751ff3b5a2252f6e4063108bda3ad4e3f2718aa5182db2e71746071828a1a1814e2f2d68be22bc4a0338b8a0238f51f7276a10d103c13e10351df279a2ea84f50fb0c992911d5c0822cc875528dc04a28d937540cc32e480500f31c8c662bc4f6f49f868a49c4f17006801e0744eff0c9a34d348cbf62bc4ce302b80fd316c07e49e4a3f2b3837928dc04a288d2ee262c3324e144a72f283f50eacb660ed438f33985250a2c5a237841cb7dd838d068cc4a33441632ca80720de40d33dd8f2603441230cb945d044d15a4588326466410b2db83bd017c0527d1404b0588122044805e15389aa262810a068836a0128de616485a665789ae28f826a26a86d611796f207280ae0a285ea0ef8b6e0ea84021398a8a6748ce25ef428b02b8a3e28d89ae1ab84b213283be80383aa563814d012c1a204489aa262810a85286d60588122117854e28e8a360a286ae67484a62d984b213383be00c804a28884422fda01a3788eee56b8c59288c04a1298122044828a1ab8b660ef80ae1328a225ef4ce3667926264a4a2326b898a0bf8236082920a48c832647d404b1298122044828a1ab8b660ef80ae00c84ca13384b205899d2068836e04297526489986604811e3e58f9a3e890f63cc8a2211097b2076804a0554a2336c854e28e8a366608bf68068af26638ce23898b0634744a76578162044870601781a23bf84425ef812290e8d2210a84a6044828a1ab94fe0db836a0428a3626b8a223bb8f1667a8f6e1f399e2218881e5254f6f2eb81060408ae280381a68114f172a787d608b890d3bfc162674810a3bf95ae3749a113bfc162048811267489aa262810a852845e15387061b58eee316d57e3169719348d6e2657428b05886f204441a3044816204881a2017410b0448162048805e04281a373e90ae2d981a202b843a0ef41a365798ae0f79761042c1121b58162048845e017854e3bf99d2042842a110995e64a97be04681a25bc81ca02b83be2db9a022f283fa3ef8faa0828509068d92a046845e90e9a022f283fa3e7900a68486d62a88cba6cc410b657828a16489ae28f85a609a805e058836e0da81220428d223c5845606881c63db8b660ea8b6e0728cd205ca4153dbc70e16985920588efe674836e0da89ae26283be2bc80ae34e82fa7c2817e47f999e17e9929068c70e048805e2a881a205c9f0a3578ef268441a30ea80422ea81a13c5cd221c3810a0a2859226b8a3e169826a0db836a0448162048805e2a8840610084b212e83aa01086f62bc8d3a34d900e3bc4d23017812205881120db8efe0a285a616489ae28f826a04289a626b898a1bc87060bd84b2115958e0728b662ea8bb233187dd042c28a169805e058836e044812228d8a2267e810a6788d223c597be21b882a4ab94920c993093c5d6e25bc84262a284e22d68baa32b8705348c28a16989ae26282f5042d6e25bc89ae26282f628d8a221f3a3da0428bb605fa0790a2c05e0588efe674836e048854e28e89aa288898a3c5892e40ca0228098d021c382960a2995e3db90fa34899f93dbca3a2888e7e3db99d143eca3a28d84b213384562fd958e2bc8b660724d235bc9a0a56b8b0666798e233983d2348976243ea3da43588123024f1728e8a220588e7e0178efe674812204486d615386f21c1995e2a88ef2196845e67e91de56b8f15477c4ce32b96f13c5cf162a891de31697225c396825c796a67f789ce4519a0242290ce84f4c5b0cb8c59477ca9e2a895865599576553956a560953638189da2988d82682913a2c188b6302500f28d89a6288898a02b80ba07284e63318bb210987de21a9f093dbd9da56b8aa23db966a5ac86a65534f6f2a88f6e5a2868a5614f6f1a6868e54d4eff0588122044843b1ab86f1071ca3a28d8c662fd4113058812201781c64038112659843a4778efe169969d3bfd1de2a886c673e90ae2c883a612c8baa1138cba665443b2a881c604499661b181620178efe73e90ae17685ae3749995044c1c65cc81123bf9745044d73a01781c65cc8162048854e0449cfa42b83a612c84ca176844e16a85ae7e78c3232e9e6e6788f6e63341135ce81c65cc8162) (ReplayFast.packedGroup 6 0x3fa831a175861206383860fb84e17d0c8fa0915f3f80594397c5cc8e753857e0b2a0ae85883324d4943a52e947a29c8d0a2e0966e8055eff53194861c7949d7bae23a2184a3f0a382ed105c07e04c842628f84157b8c0e660e823d7b2c26e65594b9798cd0a805561319e9611793cd3a3405e1b23e823d77bcb020d95de726d82fd1cecb1a0d940931ce9ed6876a3860245d6b22ca241655ca726555c372e08db915fdc360cc857e5355d478ce9415280cd6e777457f15f8db235b862a34386d61939da915fdd4e754862a343857e7518c8e23e83321b5864e50e93520c186662808dba2df8b8251e872e03e87e1280cdfa44091063fa9fea1848a020fb8bfa8de9385754c3325335d4f0c883324ae5d470cc9491750c7fa1745d3f05f824574cc12a0915d1b2938a2e254872e8998b2e2175c5f29a9a93276a2f5619cc7a6a44fcf3458db915fdc3632383320c8943a53592ba199862237e8a76343986644b91363f3908a40884ae36e86ea2e083e22df94ce51e857e09b911970dc3324fa49bb26ea0ad1f1c8fe31d87c61d881aa06c87de1ce8041706d32e13e9215701c3325355bc703e983a0915bc360e99f96d4c8b685c5b331c79b2f2738a6e24e5657679995a07e9819593dbc26d481da7014d5b356964e5955b0336aa1b56bdcf066c05af33608622805912244b91363f5908a40885d636e83d61ba5aeb2cc87456b8cece8505ad73828ece5f686be3ae570f82982ed356c54e5938d165c34d373568d362bc5acf273a27d6a8cc7e22857177ac9aa21d3480f2fc880d597c68287356073438d0a58156535c596525975abb0db844d6acc7127d75aa32cc844d6a4cda61ae8ec56a2cda61aea2dd64dd9361165a873698eb541dd0763d45a7709c906969bcd0a38c5a673688ec55aada665a486825aa5a67199869a5b645d331d85d1697cace309841e1145a5701f963d690caca89b5a3b76a856a7225a3370d9c7e75b855e71059473fea0c55c5d65234597155a7caca6514aeb2bb8aea1c5969d68ada9e20a9ae5688c9ce88441c304a81c1205ca9a0c18dfa20541c302981c1686c6b68b75a0317c85e2367854567ec0fa8cf59f3023a22167ac98228759e32e099d335f8e061a6a14d671cace2b68ba9670c0860df59bf12f9e7566dc12a07059af0978545663c54a2b4874d030c3b20ed80c22dd598727982b60b85983052841d0c5de1a0c59c1965ed25a6bf56873819979599d6661a6868a5a156675aa86a65994997264899617b597b821a1e965dc30637e8615659c7061bc86b23bc595f1ef9fd5655c9ce82d594b2cd837d624ca5a2f99891651cada310526f33c8e1d3dbcf6e1a686a649b571b37d9719650c6b280e42cf17885f20b3854564fc0827c2593b3698ec15edcdfa5eda2815c6d71a87358a333d98a164dcad22b98c4164cc6b21bc57b72a697b556ee33a56e592f22da3910d8cede0d8592b3b78705648c1aa88f59173b7870158fcb3e0df562358f869a1aa962158fd6aa1a4963d643cd7e8be45d323b88a104dcd824228fde04d85d2341851216c436331d83611dcc77222a590b31f81b622859032a787625d558fb2e08a6e1c78d7906fc1be01043630d8a36229388062e7a1f1627c9da2998d1662e50e76279121315d0e631558f71a5913963bcc122bc58eb34298b9638c69a87b58d71ac86f9634cdf644e58cb1d89201205dfea7978a762738d0a24e881637258bb232871e7988aa5629c6b61bc58a32cf8d69627dffe8735893322880d594cd0a3439651205c81638a588f2329139621cace8d249433458941620cb7e1fa58771a6a35561bded60bc566f1798db94b5c672199966d19dc6764b59551619c62a3438e31617cc7a1ae84e959dcd8235f96750e0c41a2b38381612c71224889bd610d47e2e0935560fd1620cc919960ec16a05d804160dc9f20a1a10160bc8b223294a535ec9ce35e4f3b3238f39609c98626882f121ddd126fd8876746581f2b38ada2ec426b0b08269604dd521b99df5603c98626882f5602c992865570b23b9709601c99e249854617b57f308f8cb613957eb5fa86e21b79d2674a881a74c57eb5fa86e67509d462069d3d5faddee778881a77957e774886e676b57335cc9d0a1b99d955ccc6e21b79d0556bc0fa5cc95ad5f7c7ea1f78b267c257db3828c7a3b38eb55f5c9ce82757cf607981a26f57cb5d88e061878516481d142823860d372c91a29b90750c4d19601040e345d8041037cd7e4138312481400303780020384dbb36e896e37257c744097bf7ff976135ecd7a37257b70c1a2795ecc2c603b82f15d3c9e229b871e345974d5eac66a18897a90c4c31222157ab35f8a6e3429fe15e9ca761c797514b5c66a1979425481ca967ff9072283ca0e87a493f29b893d47ec33e48c432b47e832a0cc920547ed2d60d091f95e8c3e28d7579b0f59ec95e2c9da8d157830c1a0915dec9da8174d2f3b58d2d3e1cb223e1577718e86fd38fca6238f576f37d9ff55d9cb5a)))) (q (q (q (ReplayFast.packedGroup 6 0x5e2576712b945258b961203e89fa12b946e50a8d7e29989da61d98ea67456b712b944d372c4ae51784ae5848dca03e944d372cdca12b9451372cdca58bc4ae5184dcb1cd8ece2768e0a58484ae36c82ee53f97da3ad8c4a31d8dca27e88fe82b89b61fa87de2e7976679b808a6ce8e6d372ca6658b96b606788b6222909e2a947a712b945e37284ae51496121cd988212b89e229988ca2a9909a40f80ca81a945a1c797521e95ff7381906d620d6121cda06a12b98820bb5fe37d7933d620c26e514a1d65164a0f4438fd628391021d6988284f5ad70b082820bc4dcb12b94621cd84ae5849fda2739ad651b8d7e37258eb2df88b68b89455372dfda2a6944e03e89fa8959452517942a5008a6e0c18e0661d82be7f788b6450914e5158dca3d798ea1fca1e56b5c73612b961281a9ad626489b251380fa23f87ea1f79f862e7a1c16b5dad60b2a0ae5135fdb81a94597c5ce0a3b39ff9750ce0a3b38db68548eb56b8ce0a6b85bc7341a2a56b3e02625889ea7ac4d9b3668eb96ace08e18456cb22f96c963ecb327c257cb09b82e1584c4ae5754f0f09780860ab467319c9611283cd7e3f88fde3c3914628354ff264a21d52dc8ae22f94a252d87fa64252d70b286c5438c956862a02521ec26e60244af21e84ad037c9e21d780dd307c6661a0944921ecc1e21e8b82278833253699d250e506f35fa14d307c33253383321cd887a2e0877e36c8ece41b93ea4388c1e77450e329f8a8252e949234598f9307cece3829fda2ec8c1e2c88e6d41bc7363b3833221e8b8236c9dd23b38e0a1df9fda2ec92da26ec6464e1417b03e88fe84789ba09181a606b817a84649bb03ea11e06b88fe0918dbe6f181760a094fd074c23609188ea074409327e8292024487b75387362a6906e03e89fa0cc943a0c1866626e94da35f8e065d89142451914e4228f5e56694160af97ca0c693ea81a94ba24689ce2608dc61d68b7e86b87ea52988f621e8dca52449bb753906e0cc959a1cd94ce26e9ad541cc6824b5506f0cc9479407c36a1124dbf23d9d3d36dcece382a1051f1c1b631f90e11cdd01e51a901e51887367f887c64078dbe513975241b4783273891a36d9ace440911641c90a21e08aa541bd42a23e89ce3428a7241b8f52441909636da3f251587fa25f98ea35f85d251b58eb0c1818e06d831a1a493a541bcdfa29c9e5e7fa893a38a871a8064dbf36f9fe240787c603e906e566940141bcd0a41b47c74078dbe516a09236c873623e9ab21f1901e7f8940251398ea4f5a33a50a58eb5008d8229a89da807933e44091163f59ffe428a08663aa3f24e9945606d9d416acdfae0a482966ac5d1b30c84591f1c2ca8f8a1621cd88fa36c901e7f893d64cf8a6a3439ab25139c361f191056acc9f229e891e7eb872e03e9d1a0a187de2699ab204b88027c558eb500a08a51b479f1d788b21e747371cd9fe15aed6ba566c2ca82b47371cd901e36f98ea514945a566940234280fa41bcd8241b58eb36f873640794520b2901e82b959b29a89da51698ea5134dbf7fd901e4a947371cd9fe1251c0ba0ef473781e901e56694524f5873651847c77faa0c650a473734389f24618a6a27687365008d8285b9a9244088ca22d9ffe513945682280fa1f1946d1cdd18629a89da0b2a3e21cd91164288aa622b88ca22d944e515a12203e876248081b260d80411cdc9f24cf82ca8f88d0e461891e36e8dbe70d8b7e35f944e51b88fe03e911a2a887ea1f898361d99ab21cd894680d812e67e607b81ea0934079461821c2be1a7a0e981edff64079fe24a9945246189da29a89f2858a01e50091024459ffe428a08a2a9946e23288b6513945603e87c760d87c5817cb322cba021811cd0e85b601f85882964cf940284f9f5e2df911a513601b2fe8866805c17e4dd5ff70c99fe3407945d58dc69258d5fd706d889d20dc7f620d559b40795995d4cb824cf506f27e8a6a276906e5d49a9209b871a22ba1157e6c6b26455f7b451908a36d5f4f2e0966d419e1ce41999557cfc6b21c05a7729c9a757c5c8f61cb88617b2e18e184565f0298041407c57e70149c3273a2cd15fcc8e407965e4509e5e0c8833215f983e4ae89c20a59ec9270d65e451908a35f935227094167d7947a27e80fa5ec82f20b093866f188fe53349c38589fd252e89c28b357a703c82ed407dd4e7c5833250594da40794ba2738a72342a16e4419fea7cf501f0cc901e52482be19c8d8260f857e27c82967eb935280a947a3588d3a7d791023f585d60e293ba807943a1888dfa7d3501f5e986720cc901e1ba9af31889439407c3323ce93520af8672405901e073908a7d7947a50e83060c694ce063a1215e9ca763608f3a0cc9af252e89ce5e9906e5d4947a09b871a27e80fa533a1126f0c8fe1f75af31b9983e3ce833215f82964d484ee4e194ce4ee8c7a50e89f20af8672360830637e9af28258d06144a02628c826a7d391027d7947a5ec9bc17d7c9e288d5f4f0c182be0738fd6) (ReplayFast.packedGroup 6 0x5a7588356ba0ae0b082c660e99fa53789da03e8dbe02495ae82b82c60b0983a620824622b823667e82ca2a990924268fd642294be4c689da4d5941a62787824ef93ee8da828e89458832988a66523558f04f966147bc62641a51eb03e89fa799958e26d9bc22ea409356b8091475d1d647491ea47b91ca8ce91b145dd17a45d868a458409303e9836024988260e5627276a2f155fdede0df8b2a1f9552704f841d024c09203e824622b823606399fa60d9e660bb82ca0a582928daa002186952655f941a3609ffa58994464f496433439c5d589e3364fb557f506957e589964254cc68a54c557f1a794ea510953337e830675f8f52823a3b218355274c79532549957e3608d0e7179315800d9be1bc556f55b9ffb4faa33650e409303e823660d864229f80928da9e661bc87060b29fe33b486d17f6c3f27b083917f5d94a1158371591cd7e36096457f1d1324288e3d7e8c0727d5cb2a0df5f5324a891e0ab5dab60285e961bc9f20a4986d75fc3060af868a0c64d5729f8d568338e6d670c5a667059bf75f845a66f844975fc086652837e1158ace04f84be10751db27ca0dd471dd7e76a855272251bb46e91c64769f2b0e29f171459cb1750e0025d851833648d8a2bc9fca4605c4331d8e0a47f441b27f8de10e0c582108841a15180360e05c230148155700c3e29065ba302884760e55b0702b81056acdc6a72183d67185a1b708856672259832dda285175cd861755747191974563aca7e3828e6d632c91e2498d75627cd8282157b33698ec5250cc7e2504a132848319106c02200784227ca84195d9dc42713856e7085127276912541cc3324dd4ba32e88b9680d4d4b3b8a0051cfcd4a27b873d19dd07219d4dc32788dc1583c6b658352e727192e51cdc9c61cd493f272893d5d4c9fa5ec4f8732b8f855c3cbf266056db17684b27d49f561074e9b22c8e995b3c9ce6c156cb2a5a2715b1cda68a656bf3638eda68656bb1ff8bf55adccf635d56938fe80761d48b3a379567730c88f221a567331e91fd598c456652844941aca6a271906938dcdf638d564b6e882027005633322894158bcdf63a447731fe8771584d6ca5af560f3b7a2d5572c9ee80a51832e68ddd1d0c9da1d0517f23a98c936dcb9e36d4e031a4966137fc6aa8734dcb29aa0c936dcb922bc4d33345960d344c9228b04c5729a9fb9250c1b623887fa22847c730f8e7d1e0cd1685b474329889411cdca6224e473323c8cd106fc74225541bb06e81bd12bcda61ac8ec10acc8ee8ae417b1d887c5037cc560ac96121e0873205e877e1cd80de12b946203c8a8223e8c2a344886629388028fe9ede1d48b3a39f864a08f845233484c669742b358487821cd80de2a084ae34c8db60b982b25184db712b961203787362a0878234c89f20bd89560b0870e5188d12200a0a534ccdb60b98d3136dc16e27c82f625582c21c3a0a50acc8fa34482b2200913d34cc16e461913d344ca8281f4c5703784ae8054a533458e3e7f19c351e0c4ae31594611ccc17a278961203784ae1cd8a9a81a87321e096725b395ca0af8d822468b8284fa276440875a1d78fd65b1a08623887fa7f596311e0d6121cc8736037817a12b962e81a8a9a500945a592933e0af8d8229891022e09ffe1e0942a3419fde36d946d1ccc4ae51784ae51884ae584873681a80de5168a62461873203c817a278877e2a088fa344898e26482ea750946e35f8d327ba8a52200a1925c34d33461816e089970e864942a294987622788be5154c5703784ae8059f41283dab2450473312b946212b873658480de517a06a5168a620bb826e05e89e22a08c2a283946e35f942a1a6987638188be87a94564509e4a797a21505ed62e31580de58488fa5ad817a27e80fa0bba0ae26d82c21f787320ab4a0f36d9f1616882ed05ed6125ad89fa03e9ad61cd80de34c88fa0ac8c5612b8a9a7f6940227382be05e93a61a78dca51b8a0e4cf4dcb53f9d4134cd6120b2a0ae5ad4d138959fd203c80e60a08042200816e7ba4c5758480de36c89f231596b603e88f6254872e85e4c5758489f203788fa5ad80fa1cb9fa282b40df03784ae5174ac726882c68194a1b10084551e9c76e26f40df12b94521e980de37284ae6279459285cb8237140df12b945234c8dca12b88ca29987a65a496762768aa6426908a4249ffe3f581ce51b9402460917e1a99ff20afa16e3a585d62868a163808dfe3448b560c680de2b184aa31556932768a6637288ca2a9961212b873634c909a382908a27c8a7e1df89da500a16e34194623b3a28d1e9c4ae1e993d5592dfe25004d3312b945229984ae5848dca1cd8d3251b8d7e23289da2a9909a42297523714d3327c82ca2478aa2369956626f875a34c945227688ca2998aa6592909934cce0a27c8a7e1df8b825738ece34ca28d592d03e27ca25e1e84dcb12b976637296da1e9964a5ae96720afa2ee5a458830b1a0ad5aed61212b97665ae57db2d78ba95d9cdca5d996b55e2cd16)) (q (ReplayFast.packedGroup 6 0xc286660f08eee2b5a1420c44ad70098ad60df91721708ae200c83be00f8aee15285162ba926a46f4aeb00f8aee170854a27f86b645aa09a45b43c300f8aee170854a2b8803247891f23b686b67ed83c246e91cd199c65a46d9192853919e586866627591890c2d1b6271865a464983e461a14e4708e060c280fa199cd8638191ca462430b3618e86271892e246a14e27f9192009892200f803a0bf82ee0c289ae0ab86662ba8a8655391ae46291a61d796c946bd1ae472c8be44e51c360f918647091aa24b802600f82ee0ab8eda5a285a21c151c3464983e46191b603e918a24b91ca2df91c1472c02600f96e247c8eee73c8dde1c1980a16882ad470c8be032a11a40f909a38f51b760f91862bb803e2b880324798eee1c1a10615291d20ef91b618e91c146dd1b60098ad6472837e57e61073bb89fe365a00a83ca106815614f8539199854c02600f803a00c80e1853ca6a8535fef3469fed853ca62852c70e009803e00e80320c4a4024696143354895d847c9f2255495f27c895d713e3a2713855e722611b275a15d82ecbde90a5fc729fa02163bcc2663b459b021859a0dc56c72f1a409122d6c61228466728503b29a9fc68ad42e327282e224f48871d7871e1fd879e40e88855f2c29682e4e3b3778e3a33350bb0f697c90d2c34a2d590b9845cb8241b607b30c8cd578ec68e3619e3a7f75f17452905a75a5e3b3f982ba78e495f0a5895d5b3cd1636096cd7c1c2965725edb81ea1de0bb50770c1907675f5c738e19ed9660df06660593b900870e64e55fb145926b7c59c720f19cfd499d5fa49a88ca499610f2a0a2d972cdc621579cb1841c2ca840df8217b60f30b282fe70e9fa583acd922e38de9837c6ae7e943771678375336ccde8a88cd9835c2ba44360cf6d19b3e0f19b35831cade36aa05315185e964eca7e27b8d42814584b0cb92115b1dd0a1189cb943ac6b264e8c6a5b142d700c803e0b5984915ecd1a09c857a43a4ba336389f62e88de982ddcc20f89ca1826c5c20e285168249cb1825c8be72f5c273639c2673c4c873638c85123dca66fe848e73560932a89f960308a46889607f1339f9581ec08a1d2557323f9571344c03a00f830a3444f472b78bb10b8cf460b8606729f8e0a866525f212995d3d3cb4e2e2925e3d360270aba01f27ca0217d6c0627d6601b2a88f01805c0768a260034868d0e48f5ffb7a7895d7fdceca88b5fe32c6872640dd0360d15fab3bb87017cecd9627fa1467ce8de17e7cda617c560b1ad991534ccd325825a8b3428d7e86950f343c9f49572cd525725a6729f8a59321c6b627f8c85320cc8288a488329988b62205a237209cba0f19d095f6cb2a5f659c32cf99c11eec9be1ee82fd0e5c3964978b853a5cd7e3a557270ed9f96699571329e872e21756b77098cc9596ca72342a099594cede6a2457f388857d54acd9627fa1463788b225ad55130b08282803466f3459a21199c63e3b9870507ac66607a952a198951107ac65e19b9515077c1ea0779b0d49ccaa249c46730b180b1199c66619c485b2c3885958edb1e07f9b95581d6525c9965a346971134cd60634c9639585d61e546868a5855a3b0b286bd2b1c2c22b158932a88e9e624576735f9f7a63850ef5d990ee68e5f7715b9c71156c55a4715d6f71f856275b5f23318a2597b5dcf22c896890e6c04e0e69f7678b5e4b36585e9762c2ca17a5c97802a1be01b82ad71ecaca2d98d763795c773629e31223c75e2235c5718e86f1321ceda3b0a12e3ae8dea3218b2280d5c3f00b9e8d70ec6ae1c05747381868e481c5164819fdd417dd221bb9d09220cc4e1fd88825bd4f6330b8ee25d14a132a6905641789823d88a1170ac4561668451031c0c60ee5c274428e1647f5c1f36091253fecdfa3fe8e31651cdfa14586266515bc386fa00a0b289fe3638e0a3b2a0fa84ca22685186ba3498d3e7e08b5a2bc9faa17b59fb0b180ee7994c232379e4a87da3fe3088af164fded6438417305c818201058831a59ff5431df22431571f3638ec15a8c4b62d99eed348c9222498a422918d211d1c7be1d150a73ef90a559fcb2664f556f30c88653cec7ce55b41233ce8c8e04892253cecf3a4c0567b00a801e0404557155967a59f856e1549c3d5a7d21a4fa832e4bd45575a78556725856671d4557155857271e569f7079c261569c2959fd67a70e8562715567b15d856a1579d8903fc02a00780fd56bcce6148558f00a801e0ee84020de4f8f3e38fa60e5800e0fe5573620a11955bcb262ec52df11e85c94b4c2f689882ed40cdc521579d8109ec24a09e432b0ca92d240c92dd54cdb921e49dfd47ac01e56341d30968309024d88203e8dbe79982ee0b082c60b295ae60e99fa08d80928da828e021808a8d481d212f99be11486425a79f9d074c18e1bc861a19081d255b9679074d5725c7967e54c96a1024c0fa79982c20b195ae60e823667e82ca0bb809236f81d2007813e0ab863a5bc86f211284560db98fa47a9fe2) (ReplayFast.packedGroup 6 0x60699ce04581e210c885a67d438302599260e0a3c263743830d58096649838667383b60d985b66869a0d0d5c0966498bea18b854e249987267b8ab2675835667384220e0859e103a3c26669a0660698de09285c60f596ee21c95ad0d5cab26758096649861a1b683562fa862e67b8926248836e2bc8b6e63783d611c9356403932d2acc0966498bea18b99ee61c8926248892a26889861308ab20db836a2bc8b6e63783d64cb8476606813e01080a65d782fa62e4ab31309f1918bc9262488b5a2ca8af1180d87e0179829160cb6e12e83ba00a8c99148c1e25e6450702599260ed85a9126c926248a2ad0edc92624a899e2689f1a15284ba13085f10d9d1a64ca43571bc9375025c50602585220fb83560d9815262a860224989220db84562f58caa5868af24d599ee2db862d0d9c58262a43570158096046854e0d5858a3e49a050d5c3660d5850614883ee054844a4e28caa32d9aed0d9c056025811a1538b0e0d98f663ef96c60ed8499180d38a32d9a0d141c09614883ee0548a422898602160850621a84522ac8ab66838cae5804ab32ac99ed329c05601498592accab667d98aa2f183e27a6450702586021608522046854e586987201485062ac9aad141d61a67b85060f898a9141c21262a9dee3da8fae14184620edc4660ed98dd180c60261c4b17207956d180c15228983ee1808456290886a4df8ab767d8826679460318099e52acd8b23bd9ded180c522046805208481563cc8fb605486024e28ca668346035868bd60fb8926248844a0db8af22db99ee180862f0f598dd180d3561418ca61189919025c09666645976818936677452361c80520468f0a67f44972c583650edc92624a854a17699d5025c09617e9872046854e4ce83b613c84ee708849618b43b704683f24478fa213e8595025d8720ed8056046834e153824a1808b523e68fa27a58fc20d683660f883c62ac8ab61488f1a1708096637943267b46030ed8602015811a1539ab20f198dd180db0618099d60ed8056046854e67f8fca6accef67874fcb1338b6e0f79fa65d74f932c583663bddab23dd4ac324989228a843b70468ef662a83b62d48fa23cc8f9261c43b76cc9b06180811a0d3854e61c99ce67599fe014824a1678b6e1339a060ee83b602585c256b8fca3f18f1a3e78ac20fe5b3311b846a67f91be60650132f28b522d28fa64048c513bdd8aa6c186023bd4f0b3c28b513bdc11a267898661c99ce63799d616784626cc849a2d499f667f961a3799a0e1bb8ca63aa8e5e3bd5b33014811a3c25b0761c811a0149b060928052046854e1498abe3c283fd6c1cfca6accf327c35a1b249891e2c88e5a3f455ff0548a261c68a4221b891e57f99f52d4c46e2d458fb249892a15158f720499f162ec2de4a3580726889860bf5713247899a26187e61fa884a67c4c433308c415bbcb4e6e856cb01d98f9597c232114561b2d6961957fc93620a95fd586c9262488b1e8a7561701e9f5157ece264e455d701a892224a812a597557729e886955bc8266a34eb326c8eb222651c71af9a861b2455b1569d6e47146670b285ed156c55a1994c9f79186bd124cbca1248c9e7b083f9553cd9e7d852933429b3147ac1ea585485b0158859462c12a47a421b086918949cc0667f8526b0b29f9d47cc6d603751d33639ed51c3ca661c34b1b24a91d11cacb1a1ca41c308981c1479c56a40951e32019f21316cb127d6480f01c9b05110c442316414b052880d1cfca7a1cf42bb4a4803104dc2ba04d4a172788a15474c9a260151cf05f9d191e0c9ce1e0472b0198729472cb668379001470cd922d99cf10ddc3767fe41cb00380060729e2d46fc4d290c411f11a811e12641bf29e81bd46ed1ba6cf9ca20fa9cc146ed1ba0f483d66da51bb6d183da74551a746e91a66ac51bb82d9c61469c3c60f39d15464cb0e909518f27e80f60bc518b08581fe6ee51771319ee50cfc33e75395d50cfd3024a2833e4c543f711b8bca17e83f53afce0a3b38ebd45bc2ae01082c644f4a130378121282ca7218a9fed25bc8b6299896e25e8aa64279f490f0c0fa79a430b03e87e5044c0ca2dfa13900cd17a0c291a24678032044403b35f91b900cc3c24648ad6586919a276918a22f803246a8d7e00e9876458403b2998a6a46395764694033586918a276802600f803a00c9f9a0388d82009803e00e8032038916245d8a0a067960a45b4a0b0af875e2a49d7e2848f5628296ed46ec9da38198f546dcd0a25551b323e817e55b515f248871227c927138cc8f230c9711255ce327faa1651c3c9c662e42d73b6802600f82d67ed829d0b5cd8e3b68aa21c389ee2558a2e3ae86b20b54aeb713a3a21589a190c2caea0c295864574aeb0c28ae946bdd3617e9d012bacaea56191b12bac326458430b0c28ad745591611bdc6b61bd46674719f7675b43c360f91850c2d83e461830a4678ae2841a1510c4cbae379430b60f91860c287023bb919d0c2d83e461870e009803e00e8032))) (q (ReplayFast.packedGroup 6 0x126943a53493168ce94161ac8d0e53396524ee869276e4ab3203849a50e94d218989e637c9a7652e492352a940e59493b121cc80e056945d216c272516480f0b6833e4b389de126880e0c9885a4be9c1e4bf485b1268d0e29a91624bf8dca44c912e428908a2a98dba22b8b7e4c68e0a3b790ea6358cde3098655203c3264c7462f0c992fd185c3264c446030c9932117de05e180449b38285f63829446056946a1268e1637c932218b865a3a886b23ab86b614f94224f1861653a89fe826935d185c5160c1a33681c97823f6861a8238616127846a46b462f0568e0a51a8702382815a51a8ede53846033338b262c8a021171ca5628b89ee7ec8dea2d69e7d165ceae1c0449b38293f50e5c022040415b056835b4fa83324bd40a30288b4e11d8395056c15a18a8e0a1b5864e0d68ea276b435b0d6815a38286d61938499140c57e4c5449b18a9d95120c516763447f4bf833250e44331b5833d0dedede808435b1968e0a1b5864e5cc43570219f550d4ce1627f82df0b29fbe66b82f509fdca612a9d35056ce0a7019321025ca462a882ca27fa1462e89c262d79f39017c61e511405318893d1005c0160d4849a1bb980e0cf401710c854e005815a329837a0d68f7a4218f1e3dc8f420d5891e0149a6a61f9a720178b0e2f08bfe7a688122099a5a1719a625e88b4a2e1877e89aa1de69e976a34282de09f40530d480520d5854e005815a329837a0d68f6a3eb8096649863a1b8899e2918ec6268847e12095d256495b212d868e17c95a5120c48267f447f140847e1209845017da6a69c9a522c3805d10cc09664980160d484324ca4353056835602599262498922266899e1658bde0d4860216a96da2de862d180c59615380160568ca60de835a3da8fae3dd8f3202599262039a161809ed21179e75203c5960d58096649880e117847e1209e76611480f15380160568ca60de835a3da8fae5cc9f1d1d1d59e1a994f518bcaf22cb85bd0d4c596126815a0d48b1e16f89262478fd1165c016056815218b449b005815a054849a165862f1169329165c49a15380160568ca60de8096649835a3da8fae3dd8f326929f4661486e679d845e7c7449b15380160568ca60de835a3de90863c7835602599264ca843218e859612645c72c98745165c91e6be9aee2c38bc20178c026a988122098b261d19abd126ca462678eb62478cce6b69afa6bb8b022d290ce2f08c022e195ce57995be5ea95f10dec15a62a435339585bd056c356005815a0de835202599264ca842a12693564d68cce3bb86e64cf449b2479a3668f9a2e2f08b4a2be8b86430908e0178c0263d9a1d0d4c01602599264ca842a67d80164ca836e0d48db22478926359934e4d78d0a68143530d5815a0259926005932a10a8a260de8a462478e2239f8d0616499fe67b999a0d4934e4d591663348e8222b935233a84732989a910edd88a6b989366a3437b02599261088051056c0164d5815205685060de8b160ed9a823319aa50edc1521418b1620a9ab63319aed0dec152289815a290850621b80164d1415b025992610a8b2a7be40534ca8017025992600583d2014837a10a81590dec0160f198a9014c0160f198aa00583d60f4835602599260548a42248892a289987267f99f65d799ee014847a01c8162141886e6778b0a20a805e4eb90da1008f320109f460299819056e3c65d741172f7842a2cd9ef5005c016637405f2f0882a30040170d58096649854e247987201480160de96a22d983b662a83de5d7a3fa67d90260178f766119a963cc8116078882a056405f247a3fa1538b0e4098bc23dd8f7a3cc8f1e300882a01798310edc92624883b50dec01662a83e267b424b4db93961a992ed005c0160928096649837a126987267384227a79a0657f99dd092c59e673401702599260de98720d580160928b3e56385965d7424b186849a29189262488a2639f824a2bc958e16597865df978e11c8e261019eee4f184865cd4597248892a01ca459092ca26291861a39f8152290891e2d0836e21b93824e4937e68a89363899a8d026ce266b4401712683ea0268052054859266699ee0d4824a5a885066068016677409b1659a05005c1160269f461c28015165ca26291861a39f8152290891e67b850621b99de67d8596389882a5be4507290891e28999f27ab87be21a449b24989222f78b362bc437b2d9837a0fa99ed0dec37a5d744732479e9e4e089365dc437b025992601c892224a80ae010813e60681e202599262b280720de892224a80ae010840210a8b660d599fe12192164ef8cd223f980e20343b72f7a1250e0cb6e12e9fa50d5c09664991760e0861a0ed84720d58152126845a141449b58685be2b08b6e62683e263f44730d58ca6153981a7d18f2e7a59e1e62a43b70d58ca602599262fa83b60f1854e0d68f763cc9f4660643b705498027d18f2e3c483b662d840f0f596ed0edc61a2918a26586849a1168e7e62f95fa63143830d58096649854e0e098aa) (ReplayFast.packedGroup 5 0x2d32749a750b3ce1636982ce12b8b6e0ee802e0b4a0510b5d0ee66b85590acce16386a0128db415b6279f26370409712682d6025815a4f492a250e943e45e8e160ac944244296e10acc2b27e693fd0b7c32e48842b32768d0e3b78a6a37c8d8285b9c5e44a910622b861a7fa8e2a2fe86fe3ab8cd5056c0961268e16293815a0b7853e0d482b2165857a17192fa507832e3438dca487912e422936e024940670d9335171ca6a2a386262938df21459c1e4c794de0c1868a183832e3fd923a3d79d7e06385d252b819e4f086b631e9d92669887e41f42b31c4803246791620ac9155165ceda27f96e23858c8644293be4d5a09a506457b5349d464c543530b592be02582d605692ba12682de4a79c1e4b08eda1458a6a4568e161898df244296be4a586860d4928a0c1860e3fa912238e43530b782d64a7809605692ba1269c1e4b08eda16542df02582d61ac82de64592bd0b7c0961ac8da60b285ea14482de27c89fa26387023b78e9e0d485c2126815a1898e0a293931a53394be581947e0c18a6a40e8ffa22b88be1a4889a248415b02593ee3b7815a7cf93cd056c09605693f24fb93320b5929a171857a4e645c702591724fa849a3608ede3868df228b86b631ea2de8db86fe26485f618693e6342912915ed3f24bd989e3f5969e4da91020249f5e4f642df38586b20b7415b02582d64a6917238596e244293ed025c15a0259466120ca124c040c72dd80c5025c15a0b592a6461857a1208d8e3858e0a2a8853e54a85c6025448315e815a4f5849a50a86260b592a6382864e18b8eae7ef848118bc57a05682d64a993d6126942a1899186382864e0258483120940115ec15a0b592a64f5849a50a8e0a1938ea215e8e160d4853d15edfbe5009d864c042d70b582da0cf42d721c849a3858df222282d650e86262ac853e15e8eae19693ba5059316145830675e860e3fc9cfe3f792dd15ecab220388720b5943a3b68d8e1268aa25c7919a50585c615e94b90b5c62e0b58ab320386b23b687010b5c872126880e0b5857a185c3264be42d73b68d8e0b68e1618582d627b83264c6910a37a488b5ac880d21cdf6a4bd480f20393ea21c880e1268e1638294d24c5943a0ada33a5058ab22ad9a4235a8b2222294cd2b0c31e48c488b50e83064668e162938ede59484ae4ee8c4a31d8692529819e0c68f5a416938633688ae223888a51e8e325244ab721c880e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(5,14524141822477),(12,105667),(14,2292092597885236783),(18,58550957),(20,12386300099124),(23,17333968206389),(36,8739562842305169),(37,66975412),(38,4403690527253647421),(40,2165429058742013455),(44,4439367835568378503),(48,7825802244218023),(49,4006810751321329302),(52,5279627789579062276),(53,15972892756009),(55,25807876639),(56,6413607321012278),(63,20438914697),(66,32125832838),(67,24474904213),(68,5916930096207273545),(69,62215845),(71,20493046666767),(72,98448),(75,8811378329066123),(77,3886432712993730489881),(78,6836439740124292),(82,27702433451),(86,2183828630725743135),(88,31317904009),(92,7226151114709638),(94,16589229743761),(98,27425327757),(101,31318429318),(102,31318429321),(104,16593130201199),(110,7296520127323780),(111,14872049166469),(112,23391443593),(113,8495683069632170),(114,1803342973515876875),(115,211743),(116,40708746),(119,9638992945679),(122,24473272895),(134,27953996297),(146,34139101247),(154,12252776573075),(158,9714466960714244),(159,4294052922708221455),(162,4620463861109451413),(166,7507627165947014),(169,28501422229),(172,4620675314305041598),(174,34288797329),(179,2365785757620543252654),(180,4406441711528473),(181,8601642183247925),(183,19352810527),(184,1533938089839831048),(187,40183944),(192,33460399240),(194,4186954117812400785),(196,2301059780720565792968),(197,4403689086428172319),(198,10066995192540174),(202,25809723416),(207,98456),(209,39209685029),(210,7335878853892539431),(213,31320001173),(214,47219252),(215,20079522631717),(216,8988604112405697),(217,31183686820),(221,7614487032056468),(222,8600134121515173),(224,32122949257),(227,10774465836246546),(228,10351222040580135),(229,13763663172230),(230,1840990801406741001),(231,10351222040579590),(234,31320530087),(237,4403831274281687125),(240,13833189533841),(252,20486200776202),(253,10492578945065515),(254,20492643227146),(255,20492646372874),(259,20217631886863),(260,8319617449154212),(261,23398795917),(262,17625670871193),(268,77889),(270,25953398447),(272,62212749),(284,4265433515731536),(287,33338),(288,50393664),(290,25544908331),(291,3392699689545523247),(292,3908425618297865),(293,20081804331524),(296,8948796440213038),(297,20493317463083),(319,98344),(320,16808984641),(321,8319551822711436),(326,10770410850248210),(327,10774259678341171),(328,7222131957261),(329,10774259677816338),(341,8597929985124405),(342,16792832002101),(351,16808968735),(352,62740135),(358,25412323989),(370,21311373730854),(371,88216),(373,10915891057019926),(376,25549431974),(377,195449),(384,33855423001),(385,11052161512006698),(386,15965241806889),(389,24453082137),(409,16929599868057),(411,4265430291343892),(412,4439367835569164935),(413,34139046463),(435,17480533704223),(445,17626462255279),(446,17555863731388),(451,7984500742729),(456,11406618723912196),(457,11406619797654020),(458,22276404709925),(460,8495820645178057),(461,23380216818244),(462,20075361880580),(463,33480354509),(464,11971014608316948),(465,8948796169673768),(466,14595962014340),(467,15695473642116),(468,15696547383940),(469,31865277069),(476,16383072345223),(478,15833181032070),(480,25854785908277),(481,3470171787816239140421),(487,5911824375046506504),(489,4439684908055109270),(491,2291836020967344802454),(493,4439755275993715350),(494,2273154701721233339030),(497,4566455713055209645),(500,157513921144741622433232223254),(504,15970888681608),(507,32123735686),(517,7516410551450498591),(525,5987717959399545356),(531,8950033256576559),(534,7472289626206741),(537,16245767637132),(541,16383190015536),(542,64827925),(544,2292127780511710255),(545,813190783305485917192),(547,520199608588817691063318),(548,34108374575),(550,16383207118022),(551,14321487285390),(552,16383207117966),(553,4294759445659458692),(554,16383071587470),(560,14179603649673),(563,123032),(566,27836912270),(590,11970670340647492),(591,23376050819604),(592,16589230792337),(593,30917873295),(596,32805067465),(597,591423245649162930270268),(598,17418832654996),(599,16796192172697),(600,16797136160916),(603,8192407150157),(608,7588219999861902358),(610,45122079),(613,29173310630),(622,34006723168),(624,25855332248661),(640,9024549904541812),(642,4477016615448117),(643,6903811391202546714),(644,50393631),(645,25854794568233),(646,8316454608115851),(647,7570346339377648666),(648,88129),(653,58556597),(655,24333586565),(660,2183160955652041257),(674,29968112265),(681,24202299093072),(682,48883879500),(686,30917873289),(688,19352534553),(689,2309849959596811950724),(693,99984),(698,16791486146613),(701,16520780027977),(710,28368005286),(724,20493315102218),(727,8213862748890262),(733,8142874722520726),(749,33349030600),(750,217929),(758,2365785796453772675276),(761,8425243860378778),(775,34108374559),(776,1145039491980287907825858),(784,4638583196686066380),(785,8636489138272940),(789,13378805574976060),(790,22280832846357),(800,8989434394805423),(801,8989152121282201),(803,37782047),(805,17487022103726),(807,33202208430),(824,11496591528580),(832,17212950832818),(836,33612740803),(840,8390129283606186),(843,8989158429780633),(844,2328764795597528262702),(845,8918513877615797),(850,17419512439497),(851,4602447398063926965),(853,1211263844835263740750530),(854,8881054486424160),(859,17350658468020),(862,4265294464854596),(870,4620675245585564862),(877,8531210907521730),(878,50497644648),(879,14114515919496),(882,13378667594151477),(886,9024343484254936),(887,34425137384),(891,9059734283714751),(895,13449174320438815),(896,3465172476057116191),(907,8847939646900418),(908,8494098489643693),(909,13378805572876348),(911,47270111824),(924,17626207213756),(930,26267917806702),(931,26267917806654),(932,26267917802558),(933,26267917540414),(934,1173570162493812407343),(940,8989016565060799),(941,17626477227246),(942,17626477227198),(943,17557486951614),(944,17626476174526),(945,17557085609150),(959,20438893087),(963,14592735267477),(964,203559),(965,27694538373),(967,208749),(969,207625),(972,207629),(974,17073763355273),(975,203541),(977,17075106334920),(978,215833),(979,1895035234288684559),(983,219935),(984,17419511098029),(986,201509),(987,8949356799213072),(991,32252150303),(993,34558303977),(995,7317582353863036967),(997,40026002959),(1006,199475),(1007,199467),(1008,203571),(1009,204595),(1011,25854790904373),(1013,211767),(1015,215863),(1017,196407),(1018,211771),(1019,196411),(1024,31320526473),(1026,204605),(1027,8531211577296047),(1028,2273726899630396938),(1031,6627123442292869),(1032,222017),(1035,203589),(1036,17616115624485),(1037,43638870053),(1038,4404723729856053),(1039,215881),(1040,25915983165488),(1041,5393260531175440),(1042,213837),(1043,211791),(1046,217935),(1047,25953598512),(1049,4477021452532756),(1050,2256098984293591572),(1051,4476815299096638),(1052,25814942239),(1053,576997368096435623181838),(1054,7444245549811274778),(1055,7732475925962986522),(1056,199535),(1057,208745),(1058,215929),(1063,181071),(1064,220001),(1065,26746521410603),(1067,29974153257),(1068,20555726347280),(1069,7155734524663464994),(1070,2585232016109146485270),(1073,3736558609911311),(1079,7499696068109),(1080,3970782161138690180),(1081,26199199117886),(1083,16792828323893),(1084,13483184410630726),(1085,203637),(1086,23125344799),(1087,2220814321866253),(1091,10915890115400214),(1094,8495403609958545),(1097,4406377430939189),(1098,2256100638004920892),(1102,1173570163732780195902),(1103,7507623408116362),(1108,20486201562639),(1111,17552106155673),(1115,1792582160349298758788),(1117,62740111),(1119,27835835019),(1120,4620604808930645186),(1122,12943466241675),(1123,13833189533829),(1124,20080727443977),(1129,31182112809),(1132,16588959996561),(1133,591423245648336684886588),(1134,31182098473),(1135,62738063),(1136,17625666899609),(1137,9024411118173870),(1138,16037592256137),(1139,8493546444507281),(1140,9024756201652889),(1141,8883530416875616),(1142,16797136153241),(1143,4476744286105113),(1144,16592989691593),(1145,20080732949013),(1146,13218612805166),(1147,2256098984293329428),(1148,19493323295),(1149,4406374609231892),(1150,19344405008),(1151,17557086397166),(1152,14321486209675),(1153,1173568190860884732442),(1171,45138449),(1173,17479191256616),(1174,16522650639912),(1175,16039741299332),(1176,17549418652825),(1177,7191378924716625),(1178,17549015993497),(1179,17488635882218),(1180,5782117830693),(1182,17140997254809),(1183,9024618094750381),(1188,11971292707461705),(1203,24184645657),(1204,7613588840718468),(1205,17480567042711),(1206,17626204326588),(1208,24473325193),(1209,23380216818196),(1292,31320526470),(1325,1201707076939916691937353),(1342,29976250409),(1343,64828040),(1346,25028816324684),(1348,33467740819),(1353,31452649103),(1356,4618595092899598908),(1357,1921998826287383482940),(1363,8706651596096695),(1369,17552508808857),(1370,8319617449155236),(1372,2291744926631234708065),(1373,8318177032639628),(1375,3898195767496872068),(1376,34426159789),(1377,51195935),(1381,17139786148505),(1382,27025814161),(1390,2256063727173652511),(1394,17139791915668),(1397,28357499529),(1399,50409536),(1400,4582417027366936095),(1410,34288796335),(1411,17557084275375),(1412,4330717392616596032),(1413,28367202957),(1414,32140284627),(1416,17478126173727),(1417,4265431905122384),(1419,26267918588990),(1420,17551303466641),(1421,2346201392622937601567),(1422,5005819829559822),(1423,32930613892),(1424,4406377430949941),(1425,8949361646300724),(1426,3752000702277491721),(1427,9016976246595601),(1429,28374539281),(1430,4477021452532796),(1431,4258763493333869193),(1432,6627054722816132),(1433,17479199915551),(1434,1173551410118320487483),(1435,51168733288),(1436,17557086397103),(1437,4349224717302192780),(1438,26881365641),(1439,16040145816205),(1440,2272956331817456446089),(1441,25924320132155),(1442,17556950844057),(1444,4494255456308529801),(1448,31317642895),(1449,34426684079),(1450,17480542092831),(1453,2365785690556790317250),(1454,8812479994763946),(1458,16315023723145),(1459,4263986234944020),(1462,25682597543),(1463,8458432946422353),(1464,17556947698329),(1465,17074694963801),(1468,34410425005),(1469,13449173906783279),(1474,16589222912648),(1475,53304491),(1476,8177301155289736),(1477,3681987733367379076),(1478,2292234987869616190),(1480,2256100635178203156),(1481,8989220301003943),(1484,49903681),(1486,33483489980),(1488,25199129),(1489,4472546357176858),(1490,8317006100077116),(1491,4265429349732917),(1492,27017947271),(1493,8670639898856598),(1496,26267917517371),(1497,2292093905168004639),(1499,26267918565943),(1501,17618139966125),(1502,4263986241497620),(1506,4476743353395732),(1508,14037734197265),(1513,20574184069),(1516,17557083487415),(1517,1155014981079349622303),(1519,28398221296187),(1521,25924320133691),(1522,28635902614),(1523,8670225555332110),(1525,25854794574389),(1526,2291727934025726773910),(1527,1996074744839839223940),(1529,67205185),(1530,4258729892200356417),(1532,2374754780591922945164),(1537,55390856),(1538,64828052),(1539,55390868),(1540,8176268602280001),(1541,25448465),(1543,33347719880),(1545,28360124552),(1547,27670125129),(1549,28628559496),(1550,6837676288580230),(1551,99905),(1552,32264745577),(1554,23123247647),(1555,39895592),(1559,8988600884350094),(1561,17557084270255),(1563,15146913442949),(1565,1173497366922792039967),(1568,4476744293709359),(1569,17075375286452),(1571,600867923831183459521086),(1572,1216004459163160929973386),(1575,10915477798539807),(1576,8883537127237285),(1577,34276210863),(1586,17350251357876),(1588,1173624206928308641854),(1592,26267917514271),(1594,9024756742478037),(1595,8531211309384877),(1598,55404723),(1600,16933634019990),(1602,8493755160682129),(1603,4477021453319221),(1605,34288796350),(1608,7296516234747524),(1610,34288796348),(1611,24202298039885),(1612,34276210871),(1613,2328675710418560567436),(1614,34022482645),(1615,3970782161138690185),(1616,17626477200055),(1617,1155014416064719907354),(1618,31856872068),(1621,23381431069204),(1623,16039743163012),(1625,8883536459561143),(1627,8460704180427947),(1629,5660923447027979295),(1630,9023723931524136),(1632,2272956331818542517910),(1633,9859943408871432),(1635,3681987732563633284),(1643,32527967893),(1645,11976553863814),(1647,3447377170028371596),(1648,64309909),(1649,33349031657),(1652,4476744293709343),(1656,2292091976854295071),(1658,295536007888346133676176406),(1660,28507736741),(1662,52769415),(1664,6697630563904658),(1672,13079023746089),(1676,12943195449397),(1678,13219820810903),(1685,32930613901),(1687,4349539242445183114),(1689,4566454200288515226),(1691,6849877880154925628),(1697,17626477223095),(1698,4477021453331006),(1700,4265433515735120),(1704,8493755160682126),(1710,8319273853606570),(1715,8600133716494996),(1717,14867740567176),(1720,8989433311101073),(1722,16315023724741),(1724,16802415165),(1725,4548370948487479412),(1728,4169151857939541654),(1739,11971017158466116),(1742,17416687291012),(1748,11758256690334734),(1776,8989434381430425),(1777,25871439950424),(1792,10281065629633037),(1798,11976533369390),(1799,4406374602403381),(1800,18419642538506),(1802,8315973302561420),(1806,34410426031),(1807,32930621063),(1808,17557489050319),(1813,25953921709),(1819,6625946055496231),(1820,4421283068725254309),(1821,8777906835777173),(1822,1192337413392882056915111),(1829,8775501788295826),(1836,6274247690570773),(1847,8601367571130415),(1852,17625670865049),(1854,31197055017),(1868,14313150289544),(1871,14321211220616),(1872,24275052692027),(1875,39879199),(1876,62947871),(1882,22967089928777),(1887,19661703626254),(1890,16930540709017),(1898,6697630292061332),(1913,29043274376),(1926,16588946611340),(1930,14038809516682),(1932,16654588274325),(1933,20493318781483),(1934,8735306836505),(1935,8918308121838765),(1936,25030561155115),(1938,17136699139222),(1939,8813030684322482),(1940,7614485953326216),(1941,5984022775561750540),(1942,195425),(1943,213845),(1944,6849877807541289531),(1945,27017948296),(1946,13833189533832),(1947,32936921749),(1948,31855302282),(1950,4511425704489727115),(1952,17075369240229),(1953,12674635214932008),(1954,24473327271),(1955,32930621074),(1956,13356179985540),(1957,203557),(1959,51730597),(1960,166669),(1961,187149),(1962,17143954770068),(1963,28506688165),(1964,27432946341),(1965,153357),(1966,4439367835577029255),(1967,201515),(1969,9059252440496820),(1970,5174429134292276250),(1971,20280848440360),(1974,14595962014361),(1975,51734693),(1976,1921962274406718053513),(1978,2032968233056112547972),(1979,30915776143),(1980,25414421133),(1983,8881057728362565),(1984,16524813650120),(1985,17139791915673),(1986,15696548432516),(1988,8847524773337740),(1989,26334344288841),(1993,193335),(1994,3212407602299559465),(1995,17143959761079),(1996,32931145907),(1997,16862759955090),(1998,4620463450674523801),(1999,34426684087),(2000,16588946610312),(2001,18423400372740),(2003,26198391427625),(2004,28367202948),(2005,31320001156),(2007,25854782762537),(2009,2309849608515594040461),(2011,47263796),(2012,8178677569393288),(2014,13483945434861656),(2015,26488166565),(2016,64317077),(2017,33191962760),(2018,17131724417160),(2019,62215821),(2020,24473325199),(2021,32125836455),(2022,34288796343),(2024,31320001161),(2025,30915776137),(2026,33483489982),(2027,28642218644),(2028,17625670871253),(2030,13378805574973500),(2032,26328300025904),(2033,17418833472196),(2034,8918790232984770),(2035,13237930102648345),(2036,29039080084),(2037,6627054318852228),(2038,941830685995707682314),(2039,51304494647),(2041,215893),(2042,213885),(2044,26267917774367),(2045,17557489045720),(2047,211839),(2048,8878850631330320),(2049,17625670869705),(2050,33468265108),(2051,33460399252),(2053,16313948932745),(2054,17694254546624),(2055,16797136160921),(2056,16797136956100),(2057,2254472853191661003908),(2058,16796599294612),(2059,4294045636832810511),(2060,34289608370),(2061,17557215627458),(2062,17626477198519),(2063,17144362944706),(2064,13484350219510806),(2065,13237930103434805),(2066,34022468244),(2067,31320004773),(2069,17625670332599),(2070,5912916810046411272),(2072,9024618095294652),(2073,4620675451740062908),(2074,34013014681),(2075,34426159797),(2077,34291942071),(2078,9023792647084717),(2079,32128199847),(2080,17556679805122),(2081,10915271640109599),(2082,26267918560799),(2083,213819),(2084,4620675173498576039),(2085,7329769867481638),(2087,13237654822890037),(2088,34020360892),(2089,6836301899043977),(2090,193365),(2091,27017948305),(2092,16796194517652),(2094,16309646347919),(2095,28636426900),(2096,1778637247416739846967816),(2097,8140671262207122),(2098,13378667592840757),(2099,11429480518152),(2100,3843903184819522692),(2101,10915890115400217),(2102,12936055908912),(2104,8918858820065980),(2105,16593392079502),(2106,17625669553880),(2107,3428580797670252073),(2108,4619793293366873753),(2109,8918789697165520),(2110,34291970750),(2111,9024618900871373),(2112,8672216411090069),(2113,8777500964777625),(2114,17557486927023),(2115,17418428455620),(2116,26749511816),(2117,2292129430986062889),(2118,11547633910583816),(2119,15146924716692),(2120,16588411839118),(2122,14820737883589654),(2123,17556950855873),(2124,17557489051864),(2125,2365677497923269665942),(2126,5912387943879447048),(2127,25854790905911),(2128,17139789556377),(2129,17625667169945),(2130,33471395924),(2133,8918308660563138),(2134,17419776673986),(2136,28636441241),(2138,20080190573060),(2139,25854794051639),(2141,3898442266683978385),(2143,14868009003144),(2144,16524007542949),(2145,8599498025885717),(2146,16863704746628),(2151,10915272581729305),(2152,4477021460677180),(2154,8318658069502604),(2156,3026854291336740506632),(2158,17144231355081),(2159,33468265096),(2161,5913549028156804164),(2162,26267918564407),(2163,26267918594622),(2164,8174195730832937),(2165,6677217972756),(2166,15147331820165),(2168,11757088458445326),(2169,16589230019214),(2170,26267917808190),(2171,26267917515835),(2174,2236405611061233683650),(2176,16245767606917),(2177,1196884210842746260915354),(2178,10072565632218134),(2182,17144349288627),(2185,17626477228782),(2186,34291970798),(2188,17556950077656),(2193,8318658068952716),(2194,14595962014349),(2195,3811453721503374023194),(2196,27017947281),(2197,29039080072),(2209,1163827537165161588665478),(2210,16313948932740),(2212,34370505225),(2213,13975077886396932),(2217,25855600683096),(2218,4620674970305546434),(2222,8988604248200390),(2223,17144230548161),(2225,8742591207139507),(2226,26267916727855),(2228,17143548969655),(2235,4476738245257750),(2240,8918232810738852),(2243,8742591614003380),(2244,12524006960175),(2245,2292234987866715701),(2246,4477021455676981),(2247,8954172278895223),(2248,6626642404384396),(2249,34139075191),(2250,47723031),(2251,14038137640073),(2252,9024618890623149),(2254,4406369501080095),(2256,4476738245257759),(2261,1173497366922792041531),(2262,185125),(2265,13378666921752635),(2266,6837813727534724),(2269,4530356617359754420),(2271,4403268670215775896),(2272,1211263844870033907480749),(2274,14041762306692),(2275,24202298038857),(2276,24202298040397),(2277,9024754724996286),(2278,14592727393421),(2279,31856875685),(2281,2254473557982238286980),(2282,34291942078),(2283,14592727389828),(2284,17066905104435),(2285,33325903969),(2286,37798458),(2287,17614480629289),(2291,13764335571590),(2292,65089656),(2293,6696455190109737),(2294,31326309001),(2295,4367838971614823597),(2296,14657823253125),(2297,8495820645179025),(2298,24206058500176),(2299,24206058496073),(2300,24202299088457),(2302,31328406153),(2310,20079519484429),(2315,18281157157),(2318,32140284639),(2326,6837263969882756)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26697,get4 s26697 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26697 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x433cfd63fa90cd3b0cc768394c3b30ea3dd321cec23218ec5460dbfa80b9cd509fc27e6fe4f431138f42115516b00b82c28a151671139a561154ad734b82ba2b5515711890dd1edc7b666050cf17284621814fdb16c95053edcc3e83f4c873828f0505bd31205b94ba52f82ea3ed448b2018bf505bd15650d94be05b8eee37089fe83aa10650494c632194ca3e48fd905bd4c250d94c637094be52e816e504a33a4f990ce5328ede122416f5318dfa37094be05b948e29d9f9a56694ca51d869a35f89e262394b9455d22e0cb94b944be38a113511f74c8241442c8ee6424a3f03c8a3d2f6cd8e3768bd9366c09665042b30ac8d9943ac6ae792416f204816e52e50db3bc8705423ceda1c1416f523943605b94bd3f6d3825bc93e505bc16e51683324c4416f4c4816e3f69f9a5324fdb42394c6370816e40394c2638832e450922e7fa8dca4f98fda4e0500f3bb900d05bc16e4c4448b5bc938105bd412370908e531816e53090ce5328fb63b794c28ce848a4f950cf1a2a1ca0cb9146453922e4228f5e75f818e84894767d7934d05bd4121a28dc242394c64658c865328f92872832e4f9914e544922e3d788fa75f818e05b4c875049196321968a5b88d2e4ed9f320ea934e7ca93e5122c48a4e0508f0ba922e0cb9311066c9fe37982fa06685f1411c01e107503745d8cd105bc23e090816e8294fdb18e8fd940cc8fa30c91b28fe8cdd409c0fa2eb4d4f27f9566353501f66b85ed403c9fe83aa105122c8fa30c91b205f863a115848a3864ffb3bb9c393fdc09647f4f0b3c291a5353c6b227f8eda35387853fcd1b27b791cd22ac8aa00c4fdb02491b27ab91cd3f4caf230e9ab9060c1824074e8b23d80fa74f41a30688e893f2c84a1164f931a683063818f913edc32e48b4f9318992053dcc4ca7bb472b40d87293d9c0524f54f5346991ba01c99493d0c07e7d5405f18a805d014c0524fd485b21692a53badfca39c4daf23292a9311c24201a823d30adcb270b455f7119c821579d71190cb82176cd82589437333b8dad0bae0a217686423ba8f5281b82ea3ba8f52190a06e0dc42eb1c0865a4ca8f1603c82e60ba9f524179c8e3c583c60f89a127329dd22cfa0f24004c0f3d09d81176c6423baa06e1768c2a3038c468e78f71176c5da3ba8f663338f52190a06e0dc870281f8365176cf663d486423baa06e0dc87024da83661768b493d9cf521908eea81ba04e3d982ca802a0be1c082ee60291ca17b936a15d8b228b14f673baa06e1908f653d1cad23d14f7315d93693d9e04e3d6cf0a4ca4f5338085cd3d0dc8e1589ddd3cbdf924b882353c6dcea1219bf1251cb662514f0b7238f0a4009d220f19cc93c5dc8e3c2e2926de4ef71c4871622680313a8c8b64c342e303382720b84e830c992e938ecf1608d4e2b31f80324034c9b3269622547869655e4e1b08e91763354e1711d9c9d380ceea5604df32479a6514dcd9e14d8041370d2b64c4832652e453714d8d01329cca64c94d6b27fa0ea7f291821064ceb0ba9f525a04cdb00b801a0ab4ca70c992c9326d622552407b01e807e2ba4c7b27c8c79166cb1607443730dc859a5e94c7b29f9f7e71c9fc5258ca7e2584ba32b499ad2d2d0327234b3f2dd8b5e4694b1f71a9c321579cfd2c5c01e8eb45777779c5215d9c8d2adddba71185767204ab31a5869a4bc4a1b27fa055274c21e07b9649264ceda5dd8785222cb667e98889248c6b249a488b0b2a1be7998bb51f1c2960bb47472a087c51bfc6fe1d1924521cc08666b8ad20df42cf0b3a039203c5b24d7478736380963ae474760595011bfd20e0cb93511bdd2561d195891a7ca7a27ba02118bdd160f79c8516cd2ea4ce85b24d4437727c837516cd3564cd869e16c934e4d682be2a68d8234283260cc928e4cf9816483862e82b93421c3934623e86f675f818e08f817e4ca46f7271891a3d48f56797908a26087861cd462f4838e2218b916a34289c629a82c60b086fe0bb826e0a399560109fe644b86f51bfc2c20b189b6483916a29a904603e86f64d0913242886fd16cca6a1a28e224d683320c9981618b89da4cf928e48389f20a5a2520bd82ee4d089b60b090461bf90927ffa1ce4d88ede16c46ff2a9a3f222b92024d246f737ea36638a861a2fe87061bc932a3b786d260e8a191a7c69e4cd45b718e86f516cd6f24ca437716c85b618e83751a7c69e4ce93524d58eee1c18a6a1a2830637e861a0c9928e4ca863a4cc99464818d065a293611a7d3520cc933d18bc62e4cc933a4cd9c1e4d7462f56895aa57a95ba54045f730c91b205f88fa47384567ab970e55d448b3b78cd63378c6a3ce4337342870d0caddb27389db66f2848a437431f0ca85f60cd833a0c795550c2c1220c2833d0cdc32a0cd85f50c2c9b2264830907ac1ea47a862e1a1869e54e462f380952d183c4ee1ba45f70ca91fa48945d3164963d171cb0a0168721165caa22a78c9515ecd2634044af2a08869126ca7a86a435312d8235) (ReplayFast.packedGroup 6 0xae82165ad459f4c8832e48f42bb40582ba18e93665a2859e3b68d4e3d696e10aed462405860227f8d8e009ced6106a00616880264b482ba34b40270098d2d405d68e0cf46eb24789ee031460308594650ced28a0ce9209140c63a4e1448318092c5085d10a4058482140821618693ba535935250e84ee19886ea4069fea530a16252e5017140848236c9366085861a4ee94164d481ea18390163f5989e4c5510b140848228ad7424ae45e745d8451140c5025b18481140c21636c93662a8861a120833e28492f24bf866214092fa85893125309136408860e4ba45034bc92fe198861a1708d821af85e64c4891e27c85b2030a0ed120cdb2120421736c82164d98a124c842175ba96964d984821408a6a18692fe37e812208592fa36085e644a9312341829627c91da80a8a2a16c930a4c6910a4c388b65898b7e2e09119085c61a36982ca1aea16257c83c24ba93124c18b8208556eb15f84834d984815b7c8fa81e56c70cc93215afd46653496b70cc931d446d11a4c156a7140945d5a5c33e4d9c61a18e968e4e493864e3937237e969e4e28ede7e696a60bb936e4ca96964d956b361292ed53dcd0634294f50b7d2fe0b794395a7c26e0a5972205b56974b8a3bd53dd4f605b568f18e85cd5a0d8863248aca8c3534f4d39b1959ccdf6381944559be08e18447b70b287b617b49c30c19429179cd0a29c89c2179a365594e45a0594613381861109ac28209a44e7139804158fe36a3bd563b3469db9588c3065d1557b53b94421a6931d085d57a46d41df08581de58e421708581f60829b09546c69a1a5951907fc1fe08282166c44a0f3818a0d07fdb4607f9bad541d17e5415603360a19d57cc58617a55eb1a9990d086c21a6d3820e6c355cf07e82126c242070819b9556ac6aa64351b729c9a6d273c9ce46d442b10a9e9d569e0ae0cf4f1b5808f19464c42a82e4ddb77d83e272449b326389b237651835b796ea5bf88b25c1453b09885393c6de026e1879277c489f8568d0278f47174608f1a46447131c4871622751834609b9d464dbfa0799d29460dbb207e9bd53c6c2120789c0d3acd5f26584c0b57a9b4a6ec820674a476f2268eb21dba2a9301cf1a4604aaf5739d05244cc062ab8c09034ceb65aea08102cc77e244404f01380d246440ab02a80b1123c4767b3840d11ac46a123490f01c963d1dcc07256987d6243810256a8771357dede35799f128bca2e7c456070bb833d28cca32891483f20f9f650f2dcb66d683ca71f52db4b69da1580d60277d87966e056031e2878e6e252db71b9cb52e1dc7e76883e66d64b4f2d38b022e1a35a9064e2f38392da38b55ff4d793c60e29421411d63e411916557ecbea65b917e107520f00a801e0414d2b34a9fb113dd5fe70684f613b920d57ad5fa57a55ff4e9933e13c9225385d58a51a4deb2d68b6a37a446b11a9bf21189bed11ac46a38555fb08782026f54ce301c8ce1059de9217b415f057800605955f70cb931957cc0165f055eb6c582126d955d36919a1e24d9879573dda20fa9b593c6cf1a11b846a70455bb1df874d56ac0a656a55a71f595a556cc3324c6534b4d188b64d255af1ef9eb1569ccb25694f8f20694712e2c4622d38b8a4218f8d171c05a20a85c67a8816556ac22e04055a72d6a181568deb605549071df8905567cbfa38d467719d889350a946e1a39401213c84e128c89212893a154cd532783559303794651a4c6924f255474c293061c79311465d196551558f1c7942d307d4a21c794891b3cc1e1b3484f4e9884e50a558b5198d0a4eb557b342966d2fbcbee38751b735f8df646d550f7f795f6638950d55dd68e5a58d0a5a6556f53e80c5559d1c27ce554b097a399139c402139810a1365543680a0c60ee553f23b992208f552f25c8319285df26285552b05f9e19443d1463f7910d547cd1a3459729541de92640473330c8731540e28a11654f729e91d9433d0ce440504305f9f413bddee20904ac7410a16d228c7f222848a73b58ac50e6c3ca0e6405f3bd88a5014c05e01454c329c9e6152ac9ce6a254130ba9ae121cc58e21c45c720a85c515ecd8a15e53b716498a1474ceda47453b32c09c014ebc16e51641bf27c81bd497c08249751e323991e131acc6a3178c7600c8af14e0e22a3178c6a71080327f247bb27e87b9308cade71e47fb1fe8c212b1cef65ad466f26b8ac509cc27219b4d9f36a89b2367a1f94d3c1e26c95337116844a304841d2a4d3362a447a72a78daa1e952df1fd92dd4d0cece81948ab1c4871622a533725d8e8d4cbc09659c52b776e9c821589d71354c9fe35482967c1a1420bb980a4ad52df22ca1e106fc29206f51ff31d91fd4ade3da379528f3139f165bd526b2e58de5495c28609a489f2278031221c9ca22c8885491c0328da4a932a4a24d481cfea7ff861211b8e91480c28e0da85a9228c18e22851fb3659d8947ac0c617b51cb10084e146bc2c603982fd465d53e1c79541031c0c626f4baf2eb91a5)) (q (ReplayFast.packedGroup 6 0x50593ba405910b13c838a72a9e8a7e59f927369d4a1279bfd43ad03a13c93a24f1939a4bca33a4f0503b48f920a48e92228ce9219406d21e13c939d3f4d23e490923a3f49219405d4164ee868650e5013535943a18993e93f9d316535941650e93ea8ce94d13f2d4ea40e94413dbd2ce4a64aef0228aed3d5c32e5334d4b4c786a65074ac32118fc9285cf6e48246a70af86a6810a0891a8d84e28593264a292f21a89321285cf563298a160c99295285d01a0c9929d1a8d2fa83586a23f9a1c91bdc6f6285931e4c992f24c892f64be89da35246f71bd9011285d01643a94ea2b094e20248ff228550eb43a93c24e7939a27695e943ac6aa406941e3f493cd406c2be443a089405d4264fe94f24f294ee34389da6279f2685b50134d8935a4d793323f4c9da6434f7f278a115285ca164c792f64c893064c2a3263df4a173f4942253aa31e4f19486285a0853f4cfd237d9012507939e4f389da56a50137fc8d86451908a3f7a0864f09f5e4ea4fd350993fa53b948a5288d823dfc8ca5904f570c992c537fcac24c593ba5358d625368fde4518dfd2b0cac22768f7e3d5859e3f4990d3bfcefe5344fd31a8a3113bfd23a0cb931d38cd31a35ac32e48d4d63505931662793b92b0d2f60cb92190cec33a3bf8ac24ae433b0ce9315352c6a264345431508559070c1c208c871260e40c71ac809603197b12ebc1a605a84025fc40c72488da62a882ca566998232280c5179c17e30c91b25b7952a7b785e52cfcede366431327b8d960b291fa82f825e7e0a0c60c4439753e956e2cf8bad00bc02e0e54d2b1ad878533ac0263f445b3670890e0bb43bb1b4816100fc9fe46b82ca7258d968028036008803e09790ea05985b20ee4c7b232a3ed31bcd963524c6b44b8459318cb82620401b006802e21f4c576709ede021a3a5309c6561c14c2331b8c623ba47873b687852d3c6561bc40d330c895238c8d3a3588a4e5c38c6a0344aef7ac95012a5c0262b3836e30995690eadf960ea8ccd29cc4f274843cf0f38b4d123c3d61234a2b0099201060c02606049bb81a8c79260cd8a34a491b0099ec516ec02616e45bf00985bd16bc02616b45ab00985a9195c026195464b0098649193c026193457b3838579222c0267bc487f45b829d085c21665941370098135194c92a45a464701b8ce918fcee235a463b22283a9180cd9284d42cf1ac82cd16ccd9230845372bb85350ddc2960dd45a311b9011028c3d602841631bc8027009816226e4587196a10a07a416300986462558161140cb824ca43b33b38e0a4718ebd066d2b264b92ad058c02618f86464dd402700994d605880265b14163009939218e946a009c02618094da05886021408981058c60250e80261808162246819a21f89fe085861a194919a0ec86c6505931651783065db914245381228238f5e54491ae1849d7e60e83ee06397f276f43b30588652180919a066887e36589fe0859512802a1be0a385a216196522869f2e86e967a331963d066c162048887e009816218086ca06694164ee89fe46b83b28f585b1066c2ca36595f2066416321f8162085491b5aa866a555487f0cf850318085011f4c69a37d8a720af8d862468a9621f87d1255c3324bb460318089560cc92fd273d2fe0c992a1255c60250a863a4dc860300989561628602255c02625590163be8c5627382164068a6a0cc866a37e861a4be828a4c78d8645089da44e8a2a41b501b186833219a931e596a1624c450172558122009895640586c62738c560cc866a19492fa7f7914e428901a3549311406d16238f88ae5448fda74284ee4bc8a3e58f501727395963158332255821619493125658d960b289fe80382fe82b826e5a4930687591b24c24c57273895629a82164dd91864c0869a0c18a12048946635495124eb89c631594023619fde0af987645388ae3d7a20a3bd4c574eb89fe0b28d96802a1be82b826e5a4944e87591b251449cf255833d180c602255c63a08580265a3939618e8dfa29a861a25581624e389da5a782ee273950e450914e7fa90a231591b62a98d0653d816e49997ca25799fa1f382c27a7932a0dd854a2b783be46949cf37e969e8589fd205b89fa46d937a44891327ff90a26388e3e2359249255c63a37e8a6a1868a3e058938e35f89da5a7a2524ca937a2e089562738d0653d816e0dda1625f2895e0b0998d058c63a3bb900e0584abb3c28aba3c54f7f4c9832e490428b7f7a1ee50741630a28f7e05890023c285b13dfdcf237785a2602428b27f94fe0a282ed3d6c2ca0a0852a76a4f574bc832e4854d4f1358cd134bc66a5464a2b22b8b7e7fa959e337421708594cd260d6a6534487f0af891a0c189ca1d7898267a8f5621f9d7d185c8ae44e4603009946d085d5b2085458b0cc932510ccf7e4c642bb185929d085d38a18e9461009c21610c80260ae919a34b8a2910cc02653342170098216534419b0b291fa1628199009c602363843227f802656c82b910cc4320ae4603) (ReplayFast.packedGroup 6 0xb2a25656681c266f823e167881229e873e2388c5632583962b0869e7e091ea4969a9a1ca98c1167c9022a791ea66b887264d4217533859e03484c21f496721858216538461700e859e28f80d254486f219687063b6843a185816d18ec1b6491421700e8a3e544804a05b89fe46b86f219687063b686d236582ca895927a56680ca070804208588ae3bda322648887247a81424608a267ba4217012927a0b28d9627f89c629891ae09b8e3e44e9092425909a25e8fea797903e4b98d063798b7e18e87a217b942e4c1858e08547d303487063b694e5167c16e130826e00e80d21c18eda00f87d216794d51f4ceda5399672236943e47b93ed130c4c223346fb4a689cd130c6fa0348d5213046fb53386fa10c47134ac83264c346fb05b803a1bc865a03487063b6a25280286fa5338a6227194e659c941a525947e361988d1bec0d200e87063b686f280286d21be8a3e894951205b865a18594da5359316466941650e947a58f89ca1f488e2529461700e8a6227194e659c941a4678d86185963d1bec16e13084321be42d34b382d227346fb53592ba50e82d24fa44c3034803a1c18eda1bc89fe80297a60bb82f61b482c2056823208987123bd415b598840212f84c222aa0a5034d0da05680d28f4421716d85ae60e851211283ee65d40d3533815a1208dca085815a62982ba372880e27689ce03486f9056cdca62994de538931a00e8216024804a056891e27c80c220398422ed941a87493bd056c03a085809205b8d0a506947e4ef815a2034dcb1c18ef264c93ee3f98d6b5378d3b506943e70794e129cdf32818853d154db561549b3528ae15a8e0437b27c837909cca6209c4a174be9f2a4bf403b285803a3809319285ca1600e8e023d54a1700e8e0248d499337e91ed25cdcca4b89b79080d64e4d381ee0809ba5236ceee53848c7506943e4c68f9253946ff3b796f11a9d0e637245b716f825e16b459f5059316536943a3e493e913cdfb205b437737791ba24391a50d8c5b6025960d0b7d04655a403b0ce86fe00e82de40383750b7c59e00e89fe0b7836200984f23bba0ea1a3caba1a1c9fe16c8dde3789fa253f44f3533868600984f28ee4687487832e4be44f357d920a4908f92486436300e973a0dd42df00e89fe84b89923b686b682482de00985b23c242df423803b1bf803a3bf41f73f293f1064d12a50e403b0d881f6167865a1ac82de1ab82ca00e931648c94da4ee830687381924538f5e0c6897264393ea858816e4198d6209b8b820bd89fa51e403b1ab86b219682ca29a84f20cb92f24c9803a87b88d223188d6450931a4c2930e4c19fea30c8ea227e91e22368dca0bd952670a92f513cc9da1ab86b219682ca490868e858816e4198d6209b8b820bd89fa48a41f70b783621a1859e13c843a71581f64c593268c692f507dc3061a9923253693ea1a698e2453905e6438f5e07d952d1a9c32e45a44f31a9931648292f24c98a6a13c869600e88d223188d6083930a4c393063a89bb51a9c6a648c93ba32684f274246a7058832e1a3cfd2485459f16794d51a1c3627cf8ede0ddce3253343630d88fda0d892fa0d8931e0d883764c892fe3608dfa1a1865a1ad920a4c593262769c1e29a906e52a913a4bd8b8205b88d24c182967eb93091a1d2fe3609c561bc86864c6960a44d868d1a1d20248643770d893220d892fe48283761b492f24c68ede29c4377058910e707939a1a191090d8c80e3b0836235a960a0b78a163f9919a50594d653696660af9fde52a86a6451914e05b85123f78f5e0a597ca16a837628a85d675f82c60b0836e34e80420e1818e38a91c9285c9da0cb923e4879242285903a7f78dff52a86a6451816e144908a6f1837535acd6a3f99c565bc86b63bc43633b083621b4816237f43630d88ede5bc901a748436348d83620cb94390d8c32e0d8437b16c83793f5ccda0bb4ec348e832e5344ea367e99b62364d6335f8d0a7dea1cd0b4cdfa18982d10dac026007836a05d93350d8d31650593ba3588fe23f58f5e4409d7e7d7818e06794ce51e8ec252940d30c9916229a92f21a1838a5808fe23f590a24408aa67d79fce4c6930605b8ede03483623a893091bed28a4b090ea1ad86fa4af50eb4a7915a4a590ea3f88fd63d7910275f9f5e06792be4aa83624ac512f44b91c64b493ea49294154b4d1c64a6c3264be932678e92f545bc48245b92ce1898d0e8688ca51a3d3ea1a394d9499cfe635289da8c9929a49991265084d4b53aa3b2352529b36089da499912653ca3424c852674fe92f667893d9492de3a536520348f923244992213dfd28a4aa869a3df51c74b2928a4a68f924a750eb4a7989e4a5501b43a90191a3c68e8bb8972643516f4b2a31a4a6516b490923a488a0028c5921944dca6a44d93ce4fc93fa59189da1a3a356088905d44dd136507a32644951377078516352512f53c94224fd9e3a4b14d4b35294ed44ad442511944a4f4911b343a1a13f4d2421a58fd1443d232))) (q (q (ReplayFast.packedGroup 6 0x29a803200d8eee0708d9606f80c605682660858e81099d2964a8928a4b286aa1898dfa8d9830644881ce3fa9ffe184a2ca3a4897e1278319085c03200d8eee0708d960568a6a8b481be0318216458928a4bf93060b489de189a3660339a0e684816e44c9b7a27b89824289eba83a98ee31ea3ea041930a22ba201085c0323bb9d2229a973a7ea861a1968ca627383267ee8df60c192964819121070c03a00c82ea03186a206fc03a00c80363bb82ea3fd87860b38d8e31da07e203a2be0dd8cb206f95fe521a09652c41bf0318f6e00c803a00d8eee3fd82ea0b3880e1e1a07e36380c6056803e7cc81be28592f106fc03e7cc83264a592a27ca929d031c03a00c80363bb82ea1a1900e031880d064c8b23a68c4e25f888d00dc19200d803a00c82ea53593ea534810a0348d0e536a2a64409ffe50e98e24c54193070a3b6070803606f803a00c82ea034843a186916e06441c300d81be1ab803a00c82ea03480920b286f21c0861a07094ea4fc957a4688bae44f803a00c82ea35b963a05b41c3070935e4cc92ea4ce93621a686a5070c19207093f653c93221a68265070c9da29a81c235f91264bd93da61d88ca22f93de25093e1070d3fa522a0ca3439f4d06fc03a00c82ea00d80d22038d4a27681be44b809249941bf51193d24ff944a57a92fd034c0323b7836100dc03600e80320ba94d64fa94d24ee80d27e694da042990e1a59439042d4d200e89e627892ba0249479034c03600e80320ba8fe500fdcc674783c60f483d67229b767e89dcd00dc03a00c82ea00f80361208ca68ed89ce2ac86a67db403f00e80320ba8ede0b3880e00f80c6748888a108843e7b79bd27399dda0ea810900fd92a00c403700e80320ba809200f81be0c482ca00d89f282fa3e246ba2560a1954219686ee179821659c831646893c252681c2220953e52b403706f803a0c4803e186809200c82ea05b80d217986ee00d40d30ca80d100dc2ca00e803205f9f4246c80f20399eae1d4954200d9a5d0cac1922ac86924c9431306f803e186803a02480320ba880e499819106fc03e00e80320ba8aa27e68ede645880e19681be05b891e27c80c2031905e732888a108843e7b79bd27399dda4559dc106fc03a00c85e602482ea24b8d6e7b680c677781be2228d324f38f2e8ef41bf24b9dde7708d1a7bf403f00f81be00e86f2196803264a8ff202482ea05b89f282fa2560a1821659c83120c5e1ea45390a209993f64f68c7a4f7426759c82664d786a64ce43133fc91a24f09482526a0a64a3918a52b88ee3bd4267276990e41b8b82521421753c93fa53b944a52294a229aa0ca7968c7906fc03a1bc865a00c992a3fc80920ba80d303493f64f693f20cd93dd034c0d206f8fca52088ca52641bf271990e34594861c3949d034d48a528951e1c3403f00e803264a82ea1bd4033533843200e80325608ee6024803e53796e64c6943e61099d100fc0325608ed2539403353394e203480264fb843206f80d2009803a5668032802803e07d86ee47e8ba20c441f736582ca559a102286403300c943e0858ef21c0865a07d421700c94e507dc6a653741bf00c80d2009861a06f94f24c8942251196224fd41bf034802606f93ed038c80e1a180e24708f0906fc8c600cd4e2533803210c415b3418d1a13c410b770915673240c73c292e23c540330348026025803a0318eda34aa22627f91d25a296e246b8dea40982ee0bf89b60b09f367c0868636f95fa1f78bda23a845200c9839038c68e20340c703480260258aa200e80e21ac8d9a49889225ec98fa03189f2042817605f816a2a18d1205683a26248266010415b0098b6e1fb9fa63f5410b034802600e80e249898fa03189f235b816e02586b25ec8922024861a04284d208f88ae05694d22ed802635b8d5a4c598420c5415b2ed8e3e4259fea07d984246d8d0a37e83164bf410b00e8b6e46f9fa608d40e300e80e206f80d2009809205691d61ad80962ed880e042826e085816e27c82860a48395042c2ee60280e63b18c8a04291822409dc672f83d674441bf00e80920348bb606f86ee2039d2277483d60fa897106fc0d200980965c9803a0248bb620391a63d4888a1089eb205690160ca415b034802635a93ed038c03a038963200c86b602480d200980962ed880e056826e085816e27c81be0a1839746ba36a139421703480263f980d2009861a4fb8d3a41a8dfa510415b05f80260bb980a0398ec604291a63d484227b784da08b8865038c03a05f80920348026025880e3cb8bb64698f5246e842216c9ede03c88660df88ae2388aca2b38c92056816e03886ee3ad980a09b8fe647d94dd038c0d200980963b1887a038415b29ea01d038c16e0389cde3f991f64f040e334294dd034c8ce13080d2085892e0a582860a4839600e843a27f91ae1c18eda18e815a05a983a038a14a46a917a4588f9245c415b00e86f205682350e5c4c208582860a5891e24b80d227f803a46b87063b686f21b48d96) (ReplayFast.packedGroup 6 0x81a8a7e247800200e895a39f99ae28e8b7617b403b0248aa200c8daa0b2803a17a85ee0e986c9024c9f20b2891e2dd8daa17b9f827f4404b01281e207e9bcd012dc0a0849b99000e06a29f837a000403b7e0a0bd000cc3e30b803236a803a0b289f229f891e0008436012a01e0319715012c00230f8c2e36a8ae200e82ca27c82da29f891e3958e4e012812e6c089be43887760a1983a78a404b10d8b461709a4e6339996653804a6bf846e2f280922d9991e0f183924318f823e298563da9ebe3c98a8a0d183fa5e59aaa001800e5c5877e03640936bf89a636a8b7a6b783a60f89259012d9966338b46165a43a2db845e6b780d66478b020e4839a0728f825e59fda3da8a8a0d79856187848d000ca7e00e8c3e11280d2393804a3958c2e27c891e0b287a60b6892e024890a24081d603e877e63397fa66597960f7800249c8f226aa8f6a65793b26b740d330f8c2e00c8daa0b289f229f891e256a01e2bb80c76c08a3a39d926a806409327c891e0b287a600ea06a29f8e56393804a26999966b09a4e63397fa4608212024989615a93ed024c9f2253a17648d404b27c891e0b287a60528daa2b89b0226f8a5a4388776051a0d100eca7e0b2986d00dc03600c80920ba938900dc03600c939100dc03a7e6809200e804a05b89c600c939603180264bb937200d959a5ce937a4e38d0a1409765031c032388803a4da86564dc86265ce80c5024c0325ac404b00c804a85885cd012c09201280322cf93724da938e4e586a61a692ed031d36a4e3911a4e540930128e2200c8656659404b00c85ce403803b00c938900dc0324bb90fa00cc04a00e80320ba94d600d802600c973a01280320319f9a536803a00d93164668026534810a50e83061a6a1ee450914e3d780924ae82b60c6818e10e952a4ee8a960da94920678816529816e23b8d9e541947a3189351024c04a00c80c67e694da00e80364c5943a1a694d287b91427978026024a16210e947a17d816e4a49491031c03600980325ce804a4c5941600d803a00c82ea534943a1a280c603494da87291463d28fde03892ba4778136580826e66183da20340e303180d2012943a5349316505868a536810a0708035031c03606f83b9012c03600980325ce804a00e80320ba94464c894ea00d80260319f9a53c98e2453832642892c6024a16210e948605b85f638f88ca52740c7012803a00c82ea120803a00c82ea012932251194221a294ea00d80921bf948653ca1ee0649145012c0320389f9a00e80c68ed89da29a803600986f210e865a3298df635fa1ce44e914245390a2056804a17d930631e9309012c03a00c9f9a3298df629a89da35f913a873914245390a2056916222b8036009843a0da8a9601281624c2992e4c3917e1d88d9e7a4975652a816d056c8ae00e80322738036009843a0c9958605e85f6056417b00e803200d802610e836a2a589da05892ae205992e05b87123679505058c036009803200e817e7d091b230c952a11587ce40d40c700c80e27e6803a29a80360098092858816210e85f605b865a271817a53b931e5109482031949a875871e42688ca09b903e61d82ee25ea1c505ec9c629a8d0a05e8df635f8d62873971a44e9142797893a1e28f8d05ed48a1c394a1038c03603881be00e80320baa3b632980261bc865a1b482ba273880e873914e42891463f78f4a4228df6276803600c803a84fa16e52a8d0605b817a8ca813642e960105ec9da3df817a254819906fc0321bf8035038c03a00c8a6a00d80921bf81621b4865a06f80e2510931e50794820a28d86275914e61d90a222f80c625094ad038c1be37d803600e816219680321bf86d20ba809229a89da35fa1ce44e9146422880e0389f5e0709305038d40603888be250940d070cdfe87341bf00d803a05880321bf86d20ba809229a942653b948a27682162a9909a064d08a7d7880d056cdae4ab40e3507940650289da8c9988d031d48231e949900dc0e24fa803203180363fe803200d80c60388d2a0999739041c8ee31f81b6335844608f40c703893ea038935200c803a03882ea535803200d8eee06f8d9605680e250e8dfa00e803200d8eee03180e24ae81be8b4947a03393160ad943a0c19f9a53682ea40493ba3268d967ea81922a788ee070949204185de1ba82e205b410700e803600c973a3bb81be365a2d2031837600f8dd6041a0ce2228245041cb1a0c19fa27aea3ce04180223119e8e0638c2a2c7831a1189ec9070c03a00c88ee05f9f4230c849a40c419351e93164ee803200e94a6064949205f9f4254a920e23041bf03893ea0389352038803a00c82ea53580e206f81c2099c61a50e94164c5962253641c300d973a00c41bf038803200d8eee3fd8786363a07e05681be7cc803d06fd3ba4d493ea50e9f2a50540e300e80320ba80e2120803200d81be0388d2a3fe81c1085c8ca52d41c31be91c64a840e300e80320ba80363bb81be3fe80e106fc0c600e80320ba84820318f6e)) (q (ReplayFast.packedGroup 6 0x3968e6a35081c627f83ea73c9ff626789aa60284461b186761668be60e58a5a79b81222fc88060c2866e33282e2785409f013802616c817a1938e523968e6a35081c67cc89fe0fa86b2373809e1af81ea675855e0b9859a048a0ae67686720b989fe1918602296877a0d7970e2258489027c04e00985b205e864e34f8e5a39a8d4234981c67cc89fe1ac83761b18676675855e0b9859a02784060e9404f00985b205e864e3948e5a39a8d4207189fe0b683ea53f98060bf82ee73c89ae0b082c616694328e68a5a07d83761b1867604881d601341f70fa970e114409f0dd86c619d81f6137404f7209db66d79a2272e809e01343a70c99a7e2d741f72d6835e69f8be5071c9fe009817a0b282fa1938d263508e5a3948d3e851817a19382ca36583ea009a00a66b8cda2c5866617a819612c83a613396ba11481c607d9e290bed9c224382f9198ccfe387462f1e29b650aac9fe0aa421f523922e23488ba5c041f307e81e66c341db07c81d9081d64a08782050bac17a048416305882ea34b866204195210fac6d600c43e718b83ea0f99c691bdc17a0cf43eb0fa862d1bcd456041930d1bad20a04192251b5c24a15a46d3041945d0b8c2e204194ce55788be558465304195910f6c10651841c70928d963b889fe31b844e1069cf283a8ace3848406319848a0718d2283d86527a387b5041c3321ba86d21b58026505864e36581060f686ca75382ca47e85f25338ee2286a14670f81950f6c6ea1b5864e1b494160c883da4ae41071ba86d61b49416365864e00983224ae82ca27f8c8e82b94ce3b8993a83a8106684865272546eb1ba94d11b4c3321b486b218694da58894391bbc28601046d31b5833275386ea534864e27f85c21b5a0fa1b486bd1bad1f232346d30dda1311acc0264fa86b200986b705e93d51acc33200992f5076c9d259281da6ee46af5359af251743972b687fe0e546ab2ca8cd11a9d30a5248332514457b3628d920d9832a39f43a7365857a17b83a60c942df27f82ba7cba219034c2de03446a33a280d1041c106034469f59d80d105cc17203444e713980d11a6cc6a03446972b080d1134c4d203444c313080d11a4d042034468f1cc80d1116c45a034468b3d080d11a1d166034467f3ed80d119ee332034418306080d119bd65e034465746c80d1192dc2a034464347380d118fd71603443ab0ea80d118ed27e034432b0ca80d1187cc1a034461730580d1109c426034442f10b80d1108c422034440710180d1100c402034440b10280d1184cc1203445f730c80d1114c45203445e730d80d10dbc36e034444b11280d105ac16a034417705d80d1177c74603445cf30f80d1067c19e034459f7ff8a9105fc17e03441f70b2a00a82b81f5165c6ba80e456b05e94ce4c6833251845671118de5035c30603545032fa832513ccd960e685f1067c19e28a41bb06781b905cc19e05c44e70678ce9136c19e30844d3067963d130c19e227449f0678e2d126c19e1db448f067a395059c19e059445b0678c39115c19e3ba444f067863d111c19e80f42b306782b110fc19e553443b067887d10dc19e855443306799210fec19e34d43df067866d0f6c19e6f043bb06787f90ebc19e36d43ab06798390e6c19e7a44397067a20504ec19e04e4393067a3750ddc19e320436b067913d0d9c19e8564363067a0a50d7c19e7f2429b06782990d1c19e8204337067a0350cac19e78f43270678af1010c19e01043170a782a60229fc50c4c45a03442eb34b963655642e358496d500cc03219342d362a9a0615899990b3c2ca0cf42bb27f8de50add96a86198690a2dc4a75d856677542672528a85092cc2e03442178c080d1084c61e7f09761072c44e034403300c8655070c0e60bb801b067802a00641bf19fa1cd067d83e05e9185066c9d68e341933d880d105ec032034416f11580d1058c162545962a1a0961d058c16219e95e1058d55219f9539056c5161878d161e090ce2b1414b276966904dcd7e827410b232a1b1038cd7e638914642297d5035c69a283a1ed034c0d20358a224dd80e209240d74bb80d62629375038c0364e140d703580d21968b4d035d2ee4e180d2196a3aa41c40d34e280d24e380e23bb80d60ba8c25034c0e203582ea4e480d20429396873914642285ce4e180364db89da03582ea4e4a0464da94f685b410b03580e20ba8ede30940d34df8db2038938600d936e03582ea4e48a6a4ca85ce55c80d24de40e34e189564dd40db29a98d1035d2124939385034c8ca19040c71ec87ca26f40934578002024931a4578002024a0767549461024ce0a81d8ece61983b24d08c5e1928c2e355403b36a8ade407400300082ca27ca06a29f891e00e8b762db83a60eb8b662a8837a73e8092256828603186ca55040c700c9329024ce5a3998cce65e403b0b28daa2b7a06a17b99ae82f40030b289f2247800226e803a0248b5e0d940930b2891e27c803a42b932900ecdaa0e9956e4ca400336a8ade0b289f2) (ReplayFast.packedGroup 6 0x141869e026cde616c4017109992617e9445004c77e06080fe153802600585a61638012026817a673995a6779a066668e2603a992610997ba20a96c257684fa17140eb05e85fa5a695c618c84ee4298ffd004c0fe005858e1698026153877e29189262458a263888e7e0ca81161108b46649834e673995a6779a065cb999a5ee870a2c48ce617e811a01686324018ffe3f0902e43d90b63ef801214987263478bd22f383f2093825224c8d822878466118a129026c09a0479925026c0fe005858e02685c20db817a169802615381821df814e6739a0667d999a33985fa03a851e5868fc667f8f9e0fd414f662996a658995265f8ce62c485fa110801214797ae40a8fc6046805a1c88f9e20783fe66499722ef8c41026c11e649809a11099f5047c11667d409b03f817a005858e1698026266899e26889860fb864a02699ce5ee995a677999a046805a17e80ea586894667f97ce2d481e256840eb681891e267898637986e655d409b009809a2678986379891e673995a68199ee66698de17e83d656d95c634295c1026c3ee192961a5ee995a6779a0666698de67f811a1c28b123398bca0d28fa62d440635ee995a637975e67f811a0f48491005d95a03f809a1648026153877e24a814e005992606795d611080ea07b87d607e987a687982268d9a260188b0a047881a8a58f9907ec0fe649859207e85fa66641fb06099de679965667d881a49d41ef11095d607b95d60a881f266a99b266e98da2bf8bc60dd41f3266899e26889865f385fa4548f9a3c499ee10398dd07bd87a6879a2e668982268d80622be811e2f183763e698e63cf8ce20b68279067c22e03f418b05e9429005c0fe005818a5ee4187637999a0f485fa56f414f268812b79a86f5026da0605380fe02682b60099962291891e289844239f818665f409b053818a649807e03f8026291899a28989860269a1e110836e39f9a8e2c18e2679090ca3ef811e60c95d61f7892a2668986575812a1f9977263c81f20ae409b05380fe009877e247809a61e95d2316902a3ef819e07b82326098dc107bc92a266898603a87dd067c0fe009891e266898648b819e1f79a2657581fa608419f247922e062992603f8026247899a261817a110836e68d819e04781f260895d61f9409b2c4814e062992601f80fe0098a4628984420db809a39f83b624d8e262f1821e07b95d65ff811e3e98f1e2ff41ef24a899a26187e61f7973e07c928607b97fe04a98620aec3d257b421f24a899a26180ea1f987de07c94ce6098481062c182062409b05380fe00981821df8a42247892a05e8442109836e07f95d603a922e067a1e608787d602682a36038ce1026d926266899e0268b7a348409b32d9aee0269851087ca462908926247899a26187da0eb8bf632b821e6af40eb03a83a907fc17a609833d067d5e613e96d1053c0fe06781fe0ad814e00597ed07fc1fe24793ae50d8622531824a52f422f00597b907fc0263ac414f0ad8016053419f03f81820098a462898e7e247819e52394c607f97e2005997d07fc1fe20a9a9e3899a1d07fd7c238997ed067c0fe07f814e06780fd07fd7ee067c0160ad414f5e789365f440ff03f819e01c899a2619fa21f681fe108814e157980e0ce414f2928a4224a80ea08b814e01041ff067890e067807265280fe15782ba05e819e01c892a05b86f603e80ee010840213d419f05e819e0fa80fe1df81fe0a8419f261899a1f98b2a249891e289819e15799ce1588499067d8ca35c8dd22e5819d158da0615c98710aec91e61a99620ad998a15c93e50a8d7ba67d85c667741f332c8b9234840ff585807e266898603f957d061ce2653140ff26689867e887da08c818201f818660380fd026cbc62928a260478fa63c78bfe07c809a0f58f4d060c1821578a42289858621b818205e89a20cf918e65241832908a26161886e04585ce05e856223c88f626881820a8859a803833d0a8c91e24a899e26889860a885a60bf87720ae85b33c19a0d166cf0666480165fd458724a817267e86f5158ca42289885e1108861157c0867d444df13785b6097855a122455729d94d5146c5ba1558489140c29684744df16f90ee12244cf16399ad130c2ca1ee449b0d693d5123ccbe0c4448b0d686b507dcada2b981f5083d1fe2938ed631d88a622689b2083403b00980390b5c54e0b544377f58449104c412072421319a8211037c17a03743a733f8bed019c0661ce439733d83250ddc3d62e2435f16186750b8ca9a41d422317984c1083c49a123420b5639435081daea67ca24a0c441f710d836639e41f3641991238998e5026ca4629082e20269a2d079c1e66ef82226f841e7083820a757404b0129bae6fd81e674441db0769b6607c81f66c741db07682050c2cb361aa40133ef8fba146851e0048abe0ff412b04a80ba01042e36b29ac629641f727495cd07acb5a14041c736582b9027da0a15898ad013c1c601381ea400809d07ac04e00985b205e864e34f8e52)))) (q (q (q (ReplayFast.packedGroup 6 0x78c9c24c041d30a486ed04bc02e1ac8576035c17a0358b220098cf614f8d7282f833d035c02e2d286b1033cb0a20a8c02027dea6057407b19a97623fb860500ed46e519942a035930100bc03a00b8cf6246402f05e864e00e802600b810e00e802e0098306094817a033853e2b78baa1ac8ece0d786c62ad403f04b809d00bc03e398803a0c1825205e81d2097831e01e802e0bb407b05e825200e830639881d2097831e098807a0bd41d300985462b78f4601e82ce0c782f6799806e3cea02501ec9fa0c7403f0c1817a00f8f46566833d00fc25205e803a0c180ce1ac802666b82a21bd807a0f0895a0418bb22d9824e4c79312345803d027c146114407b0c1817a07e403b0c1825205e80ce1ac80323978e5a3988e4a0b4809e00e845201e812e0748cae3b381ea08781e260786b201e839a56941631ac86ca05892b5087c21e1ac41eb1ac845201e8aea78a96ba08781e310f839a17b8d022d98325074c03239282523968e6200e8e5e114830605e80ce1ac809e2ba804a0ae833d012c0262ea8bb60c582b500ec25200c8e5a3928e620c1817a03381e23c08cc60d28d0200e804a0748325012c6b22d985e207a403b0d28d0210b86b22ba804a0d383262d9803a4b5833d0d3c4061b2434b10b834a012843e1018c9d012c6c212f804a08f80fd0d2c6b2074843e07ac35e4ad41d31ac809e0b481d22ba41e31ac8032396825202782d22ba8e4a398830605e80ce3b381e20d181d32fc840a0748a59078e03207a842e3b199c680c86b202782d22ba80260c98b620cf86462ed89fa2d781e268e432b0d18ec50c5c9fa27a82a50c1c17a15a8ee219342db070a00e09783a90b3c26200982a214e82ca0c542bb1ac807a0f742b71ac80262b78b5e66b82d10a8c6b22ba80260b38539094c0260d5825109ecee215a42530099fa205e9605033c17a0338b9a15a41fb04886524c040cf03381064c7822e07e86b20338b262c88ad22b38b7e0eb864e3b389620948fce44091064459ffe79790a209e94da5d8943907ec33e0338b262c88ad22b38b7e09b81fa3c08efa0eb8e6280786b20948fce0a8910253697be50e425309494ca75094350a8cfce82a874109cc6b24c993165e2931107ec1fa0cf8ad200999ae36982ca17a86ba3aa864e0ec822d033cb262c88ad22b386b22df946651789da0a892a651883ae193944e4cf8e623b380ce51b8d7e371827244491164eb8bba4289fc6846819a26394560ee94510a8c22e51794662c98b222b48ace1ac83ae193944e4cf8e6280793ae345870e29494522358656489427b1ac8d1624b8a621cd8e3e0d080fe09e88b68fc865651c427b041954684386f1094d4764eb94ba0668342523865648b422f0f6931906ec1ba04841fb07e8569027c09e66741fb2ca8b220098ad207e9e3205e822e193424f19492e908bc6b23b3821f1b186764ad41fb2c88b2a2b481f907fc17a3c141fb1ac802614f8ae907cdd0e74587926d141ef01081470519e79078c1e212f84c632141e308d812106ec652047c6b24c593124c796ce4be401708d81de0058106047405f06e805d067da3216a8489000ccf20e4800235c41873908e1d060c4de1508489053d4424ce8b8250b413716b848904acd7e11c40170059281047c01649440ff005924103ac4122fa8bd607240af05e9225026c62650a40630cc9209005d20a48880161ac861a0c1974648740375f18135005c6ea00d9231004c016388801224799f2267898605e80ae17d80621f380ea670809903ac0127b7891e02b875608b9959018c01202b842a649891e67c892611688461d5899a26187ea5868b6601840af05e833e004891e02ba3fa60140af00480ae24799f224a817205e81825c440af0049ede009817a0058e2224799f22d08a422678a26261850621a869e1f081fe6708de63c180ea02b9dad03ac9262478d666bd40af3899aed005c92a2478016009801202382ae67c888a2908a260fa80fe21a401724780122d08926268801602ba3fa05e811e35d8d6616980e9047c012247a3fa67c8b42291811e173867a6498dd27a08f863488b922d999ce5d7818665640af0058012023891e67c8a4224a899a261812a1fa814e17384ae575842605c992602b85d2673999a07c9959053c012247899a261812a1fa99f224a817a0538172060c0ee0cf414f004891e67c8a42289869e538412b00580121f089a205385a604a414f004892a7cd801203fc17a1f089a279a833d03adf8a0cf40172918a26053801639f80fe5c480e903fc0fe053899e2618de60058a462898e7e05e891e00499f2290892a26887c221a817202b85f2538868e37b8cdd005c91e00499f217d8a46177817a261814e1d5899e37980167b7858e166414f0048986005892603f891e8fe84ce85f86f5047c426045850503fc92a249854a005c91e00499f229185de005811617d9926673999a17e96ad005c91e00499f229185de673999a00580eb05e891e00499f2290899e2898986) (ReplayFast.packedGroup 6 0x123c0161234207005820507dc01607d4483005953111cc01615e446b0058641085c01608544670058a71034c01603442d700582d5118c016838445f0058699116c0161a5445700584d9112c016376443f005871510ec0162ab44370058b8510bc016127442b0058c05108c016302441b0058689104c0161a1440f0058455102c01610d4403005a0d90ffc01611a43f700597490fcc01618f43eb00598110f9c0165fa43db00597310f5c01654d43cb0059c650f0c01639d43bb0059de90edc01676643b30059de10eac01677f439b0059d250e4c01639f43830058e710ddc01677e436f0059d350d7c0166e343570059e090d3c016784434b0059c110cfc016733431f0059c990c5c01671f43130059c590c1c01667242df0059b7d0b4c01678042cf0059d2d0aec01676842b70059d290abc0166c542a30059bed0a4c016767428b0059b4909ec0166fa42770059ced09cc01674142630059b59094c016765424f0059bd908bc016781421f0059e0d084c01673441fb0059b9107ac01670541cb0059d3906ec01611241a31f3a3fa8f695ca2ed416f0d983363be415b0059dad053c0164b6414b00583c904dc016052412f0b082f5047c016072410f2c88395026c01676940533d98052026409700597e5024c016156813501ec0160c4403b005816d00dc9f287683dd00cc3e6053402f6db9b6220a9b11009c8d2533401705e812e05e833e00b817a0fa96be01e89da035802600c92fe00e82ea00580368e4931a1a486a500ed302424909a7ff908a5d8932663a8092341a16e4be403760d82ee0a488ae05e807a00e911e09086f206c8041009c17a5af86b2035802e009931234586f62808026035817a1ac96be01e89da4c493024bf80364c980963458a620ba801600b810e04792fa09b8d821979a9205688ae7e192f20908eb61358eb9043c026035817a1ac96be01e89da4c493024bf80364c980963458a620ba801600b85966a18c4a04386f206886a61a4968219f41a322d896e6a4410f035931205e930201e96be1ac89da4bf80364c982ea5049319035c17a28496bd013c17a519401b4278199005c2ea05e8016035801a01a802e1ac802605f816a10e825a0978c0e0cf86a6341804e03e92561949306043870e4c540d7006802e1ac80d615d401b2228017005802e6f44017054801600b80267489ce60fa845277680720df9ede2b29dc243784621179fa673240170068015059ca7e64f4017068842e05e81ba0599176005401b07086f6013842200691a60e08165068c1a206e842246981c1068c58206841c305e84fd06ec6f6013842200641a300b80323829a863ad8da21bd804e10883ea0068aba3339355059c3ea00b8129026c09a51a41632b78ad20d985dd052cece39c40d705e81220cf84fe01380d600981c258183ea00b91a615a8cde333866e12e87ed04bc33e013c04e00b8a1a00986b21068dde362980a0d59e32303412b3338569041cd8603640ff1638f0d038c4b2059407b1b49315012c81a523403f31fa3e500ec8b622f86a61a8804900bc03204b817a0cf803e0fb817a396802e1ac861a01e942a51b81e200e9746071940101ec03e10b84220fb817a3978e5a00b861a041812a4bf932619a827a3c0931e038807a05280fe14488ae08f86b20588d4e4ad414b5d8814a4508a0659b414f6daa42e6cd403f05e803e50a86f6396802e1ac861a078930204886523b281c651b9746500403f1bd812e041803e4c940e30d0812900fc1064bf812a038817a396802e00f82ca07181061ac931e2768036048810e05a836900fc66a04a8106222817a00b86b24be85167f78122451914e05f8fde42886a6172819a0e1804a03e803d04ac1064c540e304b812a0388e5e114817a0cf827a3988026053837a0418271053c1064c7412b0388e5e11486f609e817a50a812e51b8e065178e5e398802e1ac94663c08d7e04a93ae1d0977a41888ae7ff81a104ac0260de40e31bd827a07a8ece396826e256817a1ac812a51993ae51b942a038930104ac27a07a8ece1ac812a0d0943a53494da4d484fa084412b396826e25681064c481ba09e81ea04186b209d931e39784520099ede3b380fe19586b23968e2200b8d160539bde6ea9be62c29e42434902e04a93462e0872104ac81a1c79be223f8c1e04a9479053c09e20a882620b9d5635e9e226cb9cf632d88fe418811a789814e7ff9762168409f027891107ac17a08b41bb09b8e5e396802600b86b21bd81ba0b7828906ece5a09b86f6256817a39786b2043812219493024c592fe4c789c63459d661b8812e4c996868a9412f05e8ece08b410f4c48106516404b4c18106513403f18284fd006c02e05e812e012812200f833e6848b2209b802600681d235c81ba2498cee1308f4500fc0320128e520fa802e04b9a1239a80260079f5200f404b05e812204b802e1ac8c0e097802600c83ea66b8cfe39b8a7e0ab806e04382a60b2954a2b78ad268484520128bb223f8e19)) (q (ReplayFast.packedGroup 6 0x67c9eb22d09b3a00d9ace03e8e4627a80c6092840e04e89ea7dc8222163a37d050c1da08e806104ec24a67c808e2d09b3a6b39eb227a80c61ea9756095813a02d8026010413b110800201c40fb27a80c60e48e0a0d99f720d388fe0ce40c73508472379402704e8142009403767ca06a0238b426ce8379009c3c21038df1000c0761bd80022d099f26cea06a0de40031bd80760099e6e2cea18a6ce9f0a03e87c21f2800200d824a07d4003812a06a0008e42119819d00dc0ee0bd891e26b80360b081ee11440271bd8076009a06a1d296ca08d40271bda3da08b8616179824a5b2a016247895a27c80fa1f082e60898026772840e031834d08bc6f601d822e08dc0fa117422f01d874e2b482d61224227350856507dce560099dc9073c00601340bf02f82b1009c0620099495064c1ce7ff8e923a38c4a25f89760c688a241e40a353596c602840c70d180c503ac25e03a8de67cb9c7503ac9ee0aa4007092822607d81923b88d460019a560708f1603a823283d41f7064824a0898d463b881f62a0841269581c204ca32e3c541f73b8822634f81f61138339089cee20928381081c1d60ba41df27e806d074dd621b9822d065ccbe059418360d86f5059c032070414f23c806d052c28a0c582cd037c32a0e940d30e9809501cc23601c40bf0d484b601cc1de018403f0ba86f615a8272070803e01c822608c80e601f80be0348cae1fb814e10583fd034ccd20db834a065827502fcc4a334842a065842609f824e0f184860a8407f4ee92f20cc80e101cc1c210e803e09c856a0ba81c201f841601c86f6331841a447824205f80d201084320b180be0c0804e037930e05289fa5f782965d4414b4c2806e22c8291034c2820bb407f01f811d00fc1c20ba856a09c814a047803e01fc436331807d00fc2ea09c814a05a817e07086f615a822608c80fa0d8806e014804e0378b82034930a0b4803e22c930d014d51201440d38f68cae03e806e0d8811e36c80de3d1930a08180d212c83e60c140d312280de4c280fa01b89e20d882c203984ea19680d2617932635f990e5d393224c489f20748165034c1820c78ece0da80d1081d30a32b8b7e08184ea096831e3b393224c58a6a23285da4be425b0a09fd214a8995081d00212c8f59052c2ea05f81c201c82721bd856a109814a3318cae10684d2544804e037820608980fa09642074c2970a6b598364c3835e08193120f5806d052c1c210e82ea109817e07080721bd823203e806e0fc826501fc14a5a8824101cc56a09c807201f8436052811e33196a2311435f27e86f50c5c7920e6427315a827232e835e11083150d7c1c20f882b9099c3b60a4878a0ae413704d82650d5c35e0dd87920d544c723f806d125c56e125439f2d5839d100c2c601040af1d8806d018c0ae01892310d6c4020d6417b22d821105bc17a05b41e305e81e1130c17a22444bb05e86a512ac17a385449b05e86ad11dc17a5a9446b05e9589115c17a1b3444b05e884d103c17a80643cf05e8a350f2c17a57743ab05e94010e9c17a3be434f05e8f010cfc17a1b2431f05e86c5096c25a138431346e81c10acc60a07040d30348d6d082ceae0ac401324780127ab41930ba8ee2092838234f8192001820a01e837e2438e390c1c17a4c042db05e946d0a9c0fa01b427b1f8806d013d4d25ad804d09dc4760cf42671208cc2126425b6078f462d98b2a0c942532e081c1093c27a12a83c9085c17a517421305e945501bd47a4c1833201b420b23b8ee2092845683d41eb2b580d104dccba32f8135048c2b60a2878e0e640e305e93a501cc06a01c8079028c17a51a406f05e944d014c17a0018ee203480521bd806e86f81e901bc17a1bd80d20018ee201481ea802806e0b28d9604880a201e811e05a82da0388211028c17a1bd8006122812203e84fe0348ee201481ea802806e7d4826e36589fe0288bfa3308cba184a0161348de673e825a0a18d0649b826629682721a987f2112820a4c5932246589924c4420b05e80527bf820a29d83065ed42130b28d9617a84f266b9f820e983a214d41eb05e86c619d8251028c17a11a8121001c17a0c480062e382a60928216101840d001c17a028824a01480a217d831236c81ca087831e0f8935207a8276001834e31f8caa4d2822d028c31236c80a205e8cce31c8c661038051001cb027a190be4308fbe3da8b52001a16907acb027e3824e4ec83ce3de821242184ba7a1834d028c21e0c78b02072811e33384ba131821202881e90c4c3120ea8cce31c8c6610384c21048ddd130c17a10984ba1318052072821e093821214881e90eac17a0c48b8e106840610382a50c4c17a09282a7014815904dc3aa07e878e08b40d304d8ed63638ff64cb8c5e88c8de232880d104dc1363b5809504dc1361228ed627b89fe05e82a6014885a0c44137092938204d449f05e9451058c17a2844017005816109fc01609f449b0058f19067c01606740eb00580e9060c01606044930058519) (ReplayFast.packedGroup 6 0xf782fd019c42645d8141016c08e17d8b420cb83ce004884a053803a09d814600b80b5015dde601b404b21088562148a7a2a0856a01280a2297818a00e80568fe836645d843e12686220bb405700e80a22d0808e09d818a1c68422050862245d93ae0d48b7e088804e11a8d79012cb42023827608b40332d0808e0cb812e2d0808e0cb80420b182fe03d97ca09d402f0238b420cb82c6794400f05f82aa089400b15a80320c480326cf802e0029b4200381166db80466c4815e3cd8f1e2aa8f2a42082620278e266dd9b7a3889b460f58dd26dc8bc211e837a31440330029b4200380466de804a3318031012c0466c4802e0578f363c7800a6d0800e0459b6e6de9b6a2be950a6dc8cb600cc3b2050402f0029b4200381166db80466c48812209802e6d98b4202395ba0b4400f0119b1201e85f6003803206780920169e6e3dd9b623cc815e20781966d940330029b42011807a2f79b126cd80566d182625b69b5e1b6804a3dd8f6a3cc8fae7d1850e6c896a200c404b0119b1201582624ec84966da9b762d9810d011c00a6d0826205f9f8e1099b6e6cd81660f58b0e6dc8bc215a800e0118e222ff90d27a591e66ca804a101805a5b69b5e3af8449016db360a680920199e6e6d8404b0029b427e39b6e6d1842605983d66dc8bc26cd8b0e0118e222ff90d6402800e2d982620f9848a18d83fa1b680925b69b5d011c00a6d09f8e6db82620288e2610981662df9b7a6dd8dd20138dba44590a215a8cc66d98b220038b6605f83a605b80462fc818a1268622276849e232992e0d38211011c2623898b7e6de9b76374804e36e9106797856a3319b662c883460f983260e5848a0679e4e09b9e6e655804a6d8400f83381c1002c26200283d66da81660119b76003817e1109b6e389856a02883820008cb66d8862e09e400f00283d60c483ee00283d6059803a2cd8bd66c480466dd9b460988b6e0c9800e0169b2a15c848a43f852e81f9b5d016c086163825e03f848a03a829e01389f234380a217380027f1400f0038261011c00a0f581660119b6e2cb800a2f583d66d184426709b126ca811a7088f2a3ef831209891be2db9b220e583e245440470fb82622fe811e1048592003c3766d5400b6dc83ee0989b4611b856a0039b1206e803a046824a17d8b523e68fa23ef8fc23cc8faa0559c221428046002805a6ca840a6d89e6e153858e6dd80a26d586220e3400f08a9b666dc9b4611b83ee098975a05f83f21109b6e0ff9e360f18f962d484a66d7800e04985fe1b980e2127850a13288223ec83066cf8f120b8839d0ffdb7211b840209843f30fc816508adb720fb82626d1846e0ff822a0f184031b990b10ffdb460fb9b1206e803a0468b362d48fa23cc8156057804601688126d895ba0ce43f30fb811e15a8cba6de43e76cd826215b829a0439b750f8c5fa6d543d715a8cae6de43c76c89b423e59b710ecd1be46496a20d942df0588305095c2de1e483b1031c22209580c50cbc1de27c82750bbc32e0c141cf2e081ce15a40f703d82ed0f0c17601842ef03b80410a3d512010828e03c82ed0c5c4020bf422f0a9822d04ec2c604e42470a5a06a0918a7a82c85024ed84590bad8360ba8072069804108bc22e0c540fb03e806d0ebc84656e405f31f805d0e4c62a122437b3a183a50ddc5fa062436f05b96ba139834633b80160e9421b086806104cc1325e4412f0a0812d0a8c2a215a436b18881890d9ccd215a43636a885690d7c22215a435305385f6334434f02b82568ae422717d8a2d009ce9658b802502ac0aa26f8102089434b0aa856909ec2d209e433b0b485690cac16a010431b31f85690c5c17e018418b11f81890c0c5f615a42f7257a142341a0c201342eb06b807104ec13a26f42d707782a60bc41eb07a8569001c00615a41d70a98241031c0c602b806d040c1d60404247075890502cc1d602c4063091806108fc23e0184243090806108bc22e01842d313180610a9c2a6018417f05f80610aac8fa01842a323b806108ac22a018423308c806106dc1b601841af06b806106cc1b2018416b05a806105dc17601840e7039806103cc0f201841ab06a8061069c1a6018429b1548261082ce9e082418733c81850a4ca66155427f17384ad040c77e04042771df8751099c77e1d2406f1fa806d096c7de01b4257239806d093c7be01b423b1f0806d08dc72e01b422f23d806d089c7b201b42232e9806d07dcb9201b41ef2e7806d076c7ce01b40ef03b806d03dc0f601b419327a806d04ec76a01b40fb1d9806d031c9f601b40b76b5804100dcdf62a6819223b82e9009c1ce02840033579ede67c808e2d09b3a6b3803656b9eb227a8012000858e0318392110814200984722e58221009c39209283ce5f680b60098299031c0c67ac80362d08e123828e0e0d983ae2e5834d031c63a15a403700d8d5e1b5838100dcd5e2d099f20239b3a7ac89ea031800200d80fa0e483662dc831103ec61609283460d34037000808e))) (q (q (ReplayFast.packedGroup 6 0x24382867aa404b00b801a53693161bd81c2058804e00180a237d801e029802a0058682524928e13b94a606a828e0d6403b012802e00a801600694da4c59492007818e0f082a252992de416914a0c892ba00d80a215f976e013a1be5054037001818a5d8804d00ac01a4c58016058804e0379d4d007c01a536801e005833e0f6401f00b8016006931675381620138006028802a5299492024982e1a0875e0098c4a00d803a08c802e0019492007849a05680660fd403b4c5868286f94160afa08a4518fde17583860c784e900dc23e074803e1b9887500ac2a20c6836208f8242202806a039805e0a38052023837d009d0f2009401b00b84ba005801a0a8802a08f86f602488ca074803e1b99d1100ac016162801600681b612881b206a82a21bd807e00a819a4249ffe00d402b00b81b206a80ae0a981de00e806201b808200a967d00dc0160098c4a42690aa422902200d804e001828e028848a070862a183403700589da35f81be02886d60d98b7e371401b00680160cc930d006c6f622d8a6600d818e006833a0a9806205480722a9896a2769b520139052034904a20d407300688b62999092425904e4129b52795875a1c6803900dc8b61fd8a6600580920669092425909a7ff904a422903e00d80b6795883a1c6871e2fe807208c807a0cc801501ed31260d89f205d816a0c54073275807201e80ca84e81c22df8b82073833201380a24c993125db82f603092f902dc092066909a40f908a4259fea1d789d622d8a66005815201c80ca84e879e04281c21c6882a073833202893264c48e360bd839100dc9d608f815200d40930ce81d5005c306024821208580c61bd801602d81ea03540b700b849e1fd82162998a8e0ea82da1308d86058804e00180a237da08a036914a453896625a905a41f830e6d4409300b86f608580160ea849e0a88306058804e001809202d80a20b684c223289d60414037066909a40f9096412909241388ca29987f60069d6a20e818e3128bfa09081120d9401b00692dd005c0160b7804d005c02e12780060858292028818a37e830607883ca86f82a607a819a0b68016424859e00d8211031c02e03140df0a9835e00480d102dc2a602d40d30d780a9002dd2273283d200240c705e849d030c9fe0b282fa07140bf18880a100dc03615a4027009856902dc0c615a405f017856902cc1ee15a40ab09e8569014c05215a409f04d8569024c20e15a408f0c28569022ced615a40873b3856901dccc615a4067330856900bc20600b405b0da80a1015c4823aa82560ee402f0d2802d012c0f21bd403b07782a6096402f0c0817e00b886500cc1f615a402b60d8041008cb322c98365007c00e093823a004c002059400f000800e004802a0474013003800202081b9003c00e008802a000845a01e80320998232060400f0078002003808201d801212380be79c8079004c00e01d80820078002116807a01c80b22bd81b679c400f007800e000802a010845a004807a56e995e08c8ace2b48b3a0ac841e0e8854a124401f007802a000803a05a807900ec02a00c400f022802a0038033000845a004400f0008032497800d00cc08a00a802f000807900acb320eb40171158305004c07a047808204c400f08c8165000dede004801600399f21bd82962d0808e56e800201380a211d81620c183420a982d660d82ea0b18329004c0161bd800e67c8b4202395ba064800200481da093804e02881c260d82fe11d82c6058807e010830613b834205a8219004c01600399f21bd82962d0808e56e819200083ce0049fd203081c201380a211d816201f83064be84ee0d0838a0a99cae84481fe0b4806d005c00e67c8d521bd400f1bd83ce0238b42004832e012800e005823608e82a603b802a67082820b9803205c80aa200827e21a861e07984460d180d212a402b003801603b81da0a9823a00a844205c82c28038b42023832e0f380120b080aa15a83662da8b42023832e337816e3a983a61189fd20dc402b003801607682a608e804a2d0808e0cb83ce004856a17d822621a8a321ff880203d826a0b0853216480aa0c9846215983462da83a633240170128b4202382760a59f0681a800e062801605f8032200802a06885f60aa886900ac1c20138b8202881620c186220ae4017023810200a8031003c56a2d0808e00387c609d400f003808e2d0832e053801632b8055005c14e005800e02385f601283ce2d080120d481f6088802e28c84260f7836e1eb402f0f38b42004883e296803a05087fe5c384be03783fa1184017003808e2d087c609d80160d481f6088816d005c08e17d814e28b84262d0832e3a78cae2f8806603e818600584e5003c08e17d8b420168a5600387c609d814e00b8cde10b806500bc08e2d08cd6212814e237803a080827604f9f0600b82464958041019ca5602385f60128b420cb83ce0048be2082866249b8e1e09a91da33e8276053813a05c8a2d016c08e17d804a2d0832e0168cd6019803a) (ReplayFast.packedGroup 4 0x833a0188006005800a02180be00f400b00180020ce824200380b200c801200281c1004c0ba0ef91be3dc83365ec400f000801202a4003006800200783b600b800d007c02e000801a007800f0038b260f095b9007c0161b9800675680860164003005801e1b981f200b800e00082420f082b256e91be008401f006801e0e682ce0a2800e1e582b5007c016007848208781fa0038796074401f00586e20068006022804e09483ea0ee800e3aa806209c8365006c0061c6801a007802a015809e0d5809a2f080ce0ae879201182ad00ac01e1c680161b981f1007c01e009c096005401f0058006021807602880620da803d006c0161b786e2072812201d8149001c6f60069316035801a012803a007801653693161a0802a00d93ba00981b206a804260d94ba001a1be0a380a25058a0a122402700b9492529982e1d78c4e009403700b804a00e802a005801a53693161a09492007818e06d81a606b94a660b80421fd875e4b782c260d8026414905641694ba312904a797903e4528a6e272893e1c7826e20c879a0bc8bfa2df89fe00d83a604a404b00b803a00a801a4c59492007818e03280a61bd8162013804a01f81b606994a6010828e221805252e8002)) (ReplayFast.packedGroup 1 0x81802e00580060008026022808601380a211d857e29a930a1bd89da03282a606688ca070909a2e0903e8169625000c18a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1957:=zu 37 0 [39,45,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  intro h14 h16 h22 h28 h56 h64 h78 h79 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26697 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1071,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1071,Z1071⟩,⟨bk109.1.1.2.1.2,(zp false [6,17] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(zb 59 0 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u79 79) u84 84) u112 112),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R Z2096 u112 112),(zp false [18,51] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2942,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z365,(zp true [7,11,31] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1477,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u22 22) u56 56),Z1477,Z1477⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [27,54] [46] 0 1 (by decide)) u28 28) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.1.2.1,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 35 3 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1140,(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1140,Z1140⟩,⟨Z1980,(zp false [6,53] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2781,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2781,Z2781⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1304 u81 81),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,(zp false [20,53] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2984,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1560,(zp true [22,59,61] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨bk109.1.2.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1775,(zp false [3,9] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [3,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 44 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1157,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),Z1157,Z1157⟩,⟨Z2017,(zp false [9,33] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2828,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z292,(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),Z292,Z292⟩,⟨Z1338,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),Z1338,Z1338⟩,⟨(R u43 Z2225 43),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.1,(R (R (R (zp false [24,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z488,(zp true [7,31,62] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1582,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk109.2.1.2.1.2,(zp false [33,39] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z934 u81 81),(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1838,(zp false [3,53] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨Z2648,(zp false [3,29,33] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1189,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z2056,(zp false [17,54] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2880,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R Z347 u79 79),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1360,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u93 93),Z1360,Z1360⟩,⟨Z2242,(zp false [24,54] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R Z3076 u28 28),(R (R (R (zp false [27,33,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1620 u93 93),(zp true [31,37,61] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1876,(zp false [5,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1943,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1943,Z1943⟩,⟨Z2764,(zp false [6,29,54] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z194,(zb 59 3 (by decide)),Z194,Z194⟩,⟨Z1254,(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),Z1254,Z1254⟩,⟨(R Z2101 u112 112),(zp false [18,57] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2961,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2961,Z2961⟩⟩,⟨⟨Z369,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z369,Z369⟩,⟨Z1490,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1490,Z1490⟩,⟨bk45.1.2.1.2.2.2,(R (R (R (zp false [27,63] [46] 0 1 (by decide)) u28 28) u64 64) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [41,55,59] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z1986,Z1986⟩,⟨(R Z2809 u56 56),(R (R (R (zp false [9,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z247,(zb 62 5 (by decide)),Z247,Z247⟩,⟨Z1312,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),Z1312,Z1312⟩,⟨Z2202,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z2202,Z2202⟩,⟨Z2988,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2988,Z2988⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R (R Z1569 u78 78) u93 93),(R (zp true [25,41,55] [] 0 0 (by decide)) u56 56),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk109.1.2.1.1.2,(zp false [30,33] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1781,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1781,Z1781⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 47 0 (by decide)),Z87,Z87⟩,⟨Z1161,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1161,Z1161⟩,⟨Z2032,(zp false [9,54] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2836,(zp false [17,29,33] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z308,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z308,Z308⟩,⟨Z1342,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1342,Z1342⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [24,30,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z500,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z500,Z500⟩,⟨Z1586,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [33,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z958,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z958,Z958⟩,⟨Z1853,(zp false [3,57] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2660,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2660,Z2660⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 53 2 (by decide)),Z162,Z162⟩,⟨Z1193,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1193,Z1193⟩,⟨Z2064,(zp false [18,20] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R Z2889 u88 88),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z352 u79 79),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R Z1383 u28 28),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u28 28) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3089,(R (R (R (zp false [27,51,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),Z3089,Z3089⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1624 u79 79) u93 93),(R (zp true [31,41,55] [] 0 0 (by decide)) u56 56),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨bk113.1.1.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z995,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z995,Z995⟩,⟨Z1880,(zp false [5,33] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk49.2.1.2.2.1,(R (R (R (zp false [5,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1126,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1126,Z1126⟩,⟨Z1957,(zp false [6,29] [40] 1 0 (by decide)),Z1957,Z1957⟩,⟨Z2772,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z2772,Z2772⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 61 0 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1278,(R (zp true [14,22,62] [] 0 0 (by decide)) u79 79),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2971,(R (R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u28 28) u64 64) u88 88) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z373 16),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1523,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1523,Z1523⟩,⟨bk109.1.2.2.2.2.2,(zp false [29,33] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3158,(zp false [33,39,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1754,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [3,6,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1149,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1149,Z1149⟩,⟨Z1991,(zp false [9,18] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨Z2816,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78) u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1316,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u79 79),Z1316,Z1316⟩,⟨Z2206,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2206,Z2206⟩,⟨Z2992,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z2992,Z2992⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u84 84),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1574,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [3,27] [46] 0 1 (by decide)) u28 28) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [3,27,33] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1165,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z2046,(zp false [17,20] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2867,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z321,(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),Z321,Z321⟩,⟨Z1352,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1352,Z1352⟩,⟨bk107.1.2.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1590,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [33,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z979,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z979,Z979⟩,⟨Z1862,(zp false [5,9] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2668,(zp false [5,6,39] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 54 0 (by decide)),Z167,Z167⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2079,(R (R (zp false [18,27] [46] 0 1 (by decide)) u28 28) u92 92),Z2079,Z2079⟩,⟨Z2893,(R (R (zp false [20,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z356,(R (zp true [41,55] [32] 0 1 (by decide)) u56 56),Z356,Z356⟩,⟨(R Z1407 u92 92),(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [27,33] [46] 0 1 (by decide)) u28 28) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3101 u92 92),(zp false [29,30,33] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u16 Z1633 16),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨Z1002,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1002,Z1002⟩,⟨Z1886,(zp false [5,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.2.1.1,(zp false [5,39,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1130,(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1130,Z1130⟩,⟨Z1964,(zp false [6,33] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2776,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 61 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1290,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u79 79),Z1290,Z1290⟩,⟨Z2172,(zp false [20,30] [46] 0 1 (by decide)),Z2172,Z2172⟩,⟨Z2978,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z392,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z392,Z392⟩,⟨(R (R Z1544 u14 14) u22 22),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨bk109.1.2.2.1.2,(zp false [29,51] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z787 16),(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1770,(zp false [3,5] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1153,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1153,Z1153⟩,⟨Z1995,(R (R (zp false [9,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1995,Z1995⟩,⟨Z2820,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z283,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z283,Z283⟩,⟨Z1326,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1326,Z1326⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2996,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z475,(zp true [7,26,62] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1578,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1578,Z1578⟩,⟨bk45.2.1.2.2.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [3,27,54] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1185,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z2050,(zp false [17,39] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2872,(R (R (zp false [18,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z333,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),Z333,Z333⟩,⟨(R Z1356 u92 92),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3052,(R (R (zp false [27,30,33] [] 0 0 (by decide)) u28 28) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1605,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1605,Z1605⟩,⟨bk49.1.1.1.2.2.1,(zp false [39,51] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1867,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1867,Z1867⟩,⟨(R Z2678 u84 84),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 9 (by decide)),Z178,Z178⟩,⟨Z1207,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1207,Z1207⟩,⟨Z2087,(zp false [18,33] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z360,(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),Z360,Z360⟩,⟨(R Z1411 u92 92),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [27,51] [46] 0 1 (by decide)) u28 28) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3105,(zp false [29,33,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112)⟩,⟨⟨(R Z1063 u22 22),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1890,(zp false [5,57] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 29 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1072,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1072,Z1072⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2758 u22 22) u56 56),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R Z191 u84 84),(zb 59 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u84 84),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R Z2097 u112 112),(zp false [18,53] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2946,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z366,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z366,Z366⟩,⟨Z1487,(zp true [22,25,41] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78) u79 79),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.2.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨Z35,(zb 37 0 (by decide)),Z35,Z35⟩,⟨Z1141,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1141,Z1141⟩,⟨Z1981,(zp false [6,54] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2785,(R (R (zp false [9,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2785,Z2785⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2199,(zp false [20,54] [46] 0 1 (by decide)),Z2199,Z2199⟩,⟨Z2985,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u79 79) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1563,(zp true [25,26,62] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨bk109.1.2.2.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1778,(zp false [3,17] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨Z2575,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2575,Z2575⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 44 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1158,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1158,Z1158⟩,⟨Z2018,(zp false [9,51] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2831,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1339,(R (zp true [14,61,62] [] 0 0 (by decide)) u79 79),Z1339,Z1339⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z489,(R (zp true [7,55,61] [] 0 0 (by decide)) u56 56),Z489,Z489⟩,⟨Z1583,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [33,39] [46] 0 1 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z936,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),Z936,Z936⟩,⟨Z1840,(zp false [3,54] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2650 u56 56),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1190,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z2058,(zp false [17,57] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2883,(R (R (zp false [18,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R Z348 u79 79),(R (zp true [22,55] [32] 0 1 (by decide)) u56 56),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1371,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u93 93),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(zp false [24,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1621 u79 79) u93 93),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u49 Z2505 49),(zp false [51,53] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z990,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z990,Z990⟩,⟨Z1877,(zp false [5,29] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u81 81),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1949,(zp false [6,24] [46] 0 1 (by decide)),Z1949,Z1949⟩,⟨Z2769,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1255,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u93 93),Z1255,Z1255⟩,⟨Z2102,(zp false [18,57] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨Z2962,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1492,(zp true [22,26,31] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk45.1.2.1.2.2.1,(zp false [29,30] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u79 79) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [41,55,61] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z1987,Z1987⟩,⟨(R Z2810 u56 56),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1313,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u79 79) u112 112),Z1313,Z1313⟩,⟨Z2203,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2203,Z2203⟩,⟨Z2989,(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z2989,Z2989⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1570 u78 78) u93 93),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk109.2.1.2.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z883,(R (R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u84 84),Z883,Z883⟩,⟨Z1782,(zp false [3,24] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [3,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 47 1 (by decide)),Z88,Z88⟩,⟨Z1162,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1162,Z1162⟩,⟨Z2034,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2034,Z2034⟩,⟨Z2837,(zp false [17,29,57] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z309,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z309,Z309⟩,⟨Z1343,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1343,Z1343⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z501,Z501⟩,⟨Z1587,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [33,54] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z959,(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z959,Z959⟩,⟨Z1856,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1856,Z1856⟩,⟨Z2662,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2662,Z2662⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 53 3 (by decide)),Z164,Z164⟩,⟨Z1194,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1194,Z1194⟩,⟨Z2067,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2067,Z2067⟩,⟨(R Z2890 u88 88),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z353,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z353,Z353⟩,⟨(R Z1385 u28 28),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [27,30] [40] 1 0 (by decide)) u28 28) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3092,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R Z559 u79 79),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u79 79) u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1625,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z996,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z996,Z996⟩,⟨Z1882,(zp false [5,33] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1127,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1127,Z1127⟩,⟨Z1959,(zp false [6,29] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2773,(zp false [9,17,29] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 61 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1279,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u79 79),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2973,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z380,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z380,Z380⟩,⟨Z1526,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1526,Z1526⟩,⟨bk109.1.2.2.2.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3176,(zp false [33,54,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,(R (zp true [55,59,61] [] 0 0 (by decide)) u56 56),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1150,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),Z1150,Z1150⟩,⟨Z1992,(zp false [9,20] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨Z2817,(zp false [17,18,29] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R (zp true [13,19] [32] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1317,(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),Z1317,Z1317⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2993,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2993,Z2993⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1575,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1575,Z1575⟩,⟨bk45.2.2.1.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R Z908 u22 22),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,29] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 10 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1166,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1166,Z1166⟩,⟨Z2047,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2047,Z2047⟩,⟨Z2868,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z329,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z329,Z329⟩,⟨Z1353,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1353,Z1353⟩,⟨bk107.2.1.1.1.2.2,(zp false [24,30] [40] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1591,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z980,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z980,Z980⟩,⟨Z1863,(zp false [5,18] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨Z2671,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Z2671,Z2671⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 54 1 (by decide)),Z172,Z172⟩,⟨(R Z1198 u88 88),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2081,(zp false [18,29] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨bk49.2.2.2.1.1,(R (R (R (zp false [20,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z357,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u112 112),Z357,Z357⟩,⟨(R Z1408 u92 92),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [27,39] [40] 1 0 (by decide)) u28 28) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3102 u92 92),(zp false [29,30,39] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(zp true [11,41,59] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u16 Z1639 16),(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1005,Z1005⟩,⟨Z1887,(zp false [5,53] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1131,(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1131,Z1131⟩,⟨Z1965,(zp false [6,33] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨Z2778,(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2778,Z2778⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 61 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1296,(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),Z1296,Z1296⟩,⟨Z2175,(zp false [20,33] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2979,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1545 u14 14) u22 22),(zp true [22,31,62] [] 0 0 (by decide)),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨bk109.2.1.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1771,(zp false [3,6] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1154,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1154,Z1154⟩,⟨Z2006,(R (R (zp false [9,27] [46] 0 1 (by decide)) u28 28) u92 92),Z2006,Z2006⟩,⟨Z2821,(zp false [17,24,29] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z285,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z285,Z285⟩,⟨Z1327,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112),Z1327,Z1327⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2997,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z479,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z479,Z479⟩,⟨Z1579,(zp true [26,31,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.2.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨bk107.1.2.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1186,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z2051,(zp false [17,51] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2874,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z336,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),Z336,Z336⟩,⟨(R Z1357 u92 92),(R (R (zp true [19,28,41] [] 0 0 (by decide)) u84 84) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3073 u64 64),(R (R (zp false [27,30,53] [] 0 0 (by decide)) u28 28) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1607,(zp true [31,35,38] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.1.1.1.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1869,(zp false [5,24] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨(R Z2679 u84 84),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 57 2 (by decide)),Z182,Z182⟩,⟨Z1209,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u84 84),Z1209,Z1209⟩,⟨Z2088,(zp false [18,33] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,33,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1468,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [29,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2522,(zp false [54,57] [46] 0 1 (by decide)),Z2522,Z2522⟩,(zl 63 1 [62,61,59,55,31] (by decide))⟩,⟨⟨(R Z1064 u22 22),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2731,(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2731,Z2731⟩,(zb 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 29 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1078,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1078,Z1078⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2760 u22 22) u56 56),(R (R (zp false [6,27,39] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z192 u84 84),(zb 59 2 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u79 79) u84 84),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R Z2099 u112 112),(zp false [18,53] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2958,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z367 16),(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1488,(zp true [22,25,59] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [27,57] [46] 0 1 (by decide)) u28 28) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 37 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1142 u88 88),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1982,(zp false [6,54] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨Z2787,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2200,(zp false [20,57] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z2986,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u22 22) u79 79),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1779,(zp false [3,18] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1159,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z2020,(zp false [9,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2833,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1340,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1340,Z1340⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z495,(R (R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78) u79 79),Z495,Z495⟩,⟨Z1584,(zp true [26,61,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2382,(zp false [33,51] [46] 0 1 (by decide)),Z2382,Z2382⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z941,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u22 22) u56 56) u78 78),Z941,Z941⟩,⟨Z1849,(zp false [3,54] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R Z2651 u56 56),(zp false [3,29,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 53 0 (by decide)),Z141,Z141⟩,⟨Z1191,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z2060,(zp false [17,57] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2887,(R (R (R (zp false [18,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R Z350 u79 79),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R Z1381 u28 28),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [27,29] [40] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R (zp false [27,39,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1622 u79 79) u93 93),(R (zp true [31,38,55] [] 0 0 (by decide)) u56 56),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨bk113.1.1.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨Z992,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z992,Z992⟩,⟨Z1878,(zp false [5,30] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1955,(R (R (zp false [6,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1955,Z1955⟩,⟨Z2770,(zp false [6,51,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1275,(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),Z1275,Z1275⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2965,(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1519,(zp true [22,26,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.1.2.2.2,(zp false [29,30] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [30,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z750,(R (R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u79 79),Z750,Z750⟩,⟨Z1731,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,(zp false [9,17] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨(R Z2811 u56 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1314,(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),Z1314,Z1314⟩,⟨Z2204,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u28 28) u88 88) u92 92),Z2204,Z2204⟩,⟨Z2990,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1572,(R (zp true [25,55,59] [] 0 0 (by decide)) u56 56),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(zp false [30,39] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R Z904 u22 22),(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1784,(R (R (zp false [3,27] [40] 0 0 (by decide)) u28 28) u92 92),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1163,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨Z2043,(zp false [17,18] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2838,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2838,Z2838⟩⟩,⟨⟨Z310,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z310,Z310⟩,⟨Z1350,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u84 84),Z1350,Z1350⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [24,27] [40] 1 0 (by decide)) u28 28) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z505,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨Z1588,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [33,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z960,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z960,Z960⟩,⟨Z1858,(zp false [5,6] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2665,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),Z2665,Z2665⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 53 4 (by decide)),Z165,Z165⟩,⟨(R Z1195 u88 88),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2076,(zp false [18,24] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨(R Z2891 u88 88),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z354,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u93 93),Z354,Z354⟩,⟨Z1397,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [27,30] [46] 0 1 (by decide)) u28 28) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3099,(R (R (R (zp false [27,53,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),Z3099,Z3099⟩⟩,⟨⟨Z565,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z565,Z565⟩,⟨Z1627,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z1627,Z1627⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z999,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z999,Z999⟩,⟨Z1884,(zp false [5,39] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1128,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1128,Z1128⟩,⟨Z1962,(zp false [6,30] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2774,(zp false [9,17,57] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 7 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1283,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),Z1283,Z1283⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [20,27] [46] 0 1 (by decide)) u28 28) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2975,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩⟩,⟨⟨Z383,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z383,Z383⟩,⟨Z1532,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1532,Z1532⟩,⟨bk109.1.2.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z785 16),(R (R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1756,(zp true [59,61,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [3,9,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 41 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1151,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1151,Z1151⟩,⟨Z1993,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1993,Z1993⟩,⟨Z2818,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z276,(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84),Z276,Z276⟩,⟨Z1324,(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),Z1324,Z1324⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2994,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z455,(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),Z455,Z455⟩,⟨Z1576,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk45.2.2.1.1.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z926,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z926,Z926⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,30] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1167,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1167,Z1167⟩,⟨Z2048,(R (R (zp false [17,27] [40] 1 0 (by decide)) u28 28) u92 92),Z2048,Z2048⟩,⟨Z2869,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z330,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨(R Z1354 u92 92),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z509,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z509,Z509⟩,⟨Z1592,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1592,Z1592⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z981,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z981,Z981⟩,⟨Z1864,(zp false [5,20] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨(R Z2676 u84 84),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 3 (by decide)),Z174,Z174⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2082,(zp false [18,29] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨bk49.2.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1409 u92 92),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [27,39] [46] 0 1 (by decide)) u28 28) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3103 u92 92),(zp false [29,30,51] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z606,(R (R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u79 79) u84 84),Z606,Z606⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk113.1.1.2.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z1008,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1008,Z1008⟩,⟨Z1888,(zp false [5,54] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1138,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),Z1138,Z1138⟩,⟨Z1967,(zp false [6,39] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨Z2779,(zp false [9,24,29] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2176,(zp false [20,39] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2982,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1556,(zp true [22,41,61] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨bk109.2.1.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1772,(zp false [3,6] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 42 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1155,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1155,Z1155⟩,⟨Z2009,(zp false [9,29] [40] 1 0 (by decide)),Z2009,Z2009⟩,⟨Z2822,(zp false [17,24,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z286,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),Z286,Z286⟩,⟨(R Z1330 u28 28),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2998,(R (R (zp false [24,27,54] [] 0 0 (by decide)) u28 28) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1580,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z1580,Z1580⟩,⟨bk109.2.1.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1833,(zp false [3,51] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2626,(R (R (R (zp false [3,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),Z2626,Z2626⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1187,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2053,(zp false [17,51] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2877,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z342,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u84 84),Z342,Z342⟩,⟨Z1358,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),Z1358,Z1358⟩,⟨bk107.2.1.1.2.1.2,(zp false [24,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (zp false [27,30,57] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1616,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1616,Z1616⟩,⟨bk49.1.1.2.1.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1873,(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1873,Z1873⟩,⟨(R Z2680 u84 84),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 57 3 (by decide)),Z185,Z185⟩,⟨Z1218,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u79 79) u84 84),Z1218,Z1218⟩,⟨Z2091,(zp false [18,39] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨bk113.2.2.2.2.2.1,(zp false [20,54,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z363,(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),Z363,Z363⟩,⟨Z1471,(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),Z1471,Z1471⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [27,53] [46] 0 1 (by decide)) u28 28) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [29,33,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),(zp true [37,41,61] [] 0 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩,⟨⟨(R Z1065 u22 22),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2734,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩,(zb 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1939,(zp false [6,20] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2762,(zp false [6,29,39] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨(R Z193 u84 84),(m.conC 8 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (zp true [14,21,26] [] 0 0 (by decide)) u22 22) u79 79),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z2100 u112 112),(zp false [18,54] [46] 0 1 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2959,(R (R (R (zp false [23,27,33] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1489,(zp true [22,25,61] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.2.1.2.1,(R (R (R (zp false [27,63] [40] 1 0 (by decide)) u28 28) u64 64) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z726 16),(R (R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1985,(zp false [6,57] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2807,(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z244,(zb 62 4 (by decide)),Z244,Z244⟩,⟨Z1307,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u93 93),Z1307,Z1307⟩,⟨Z2201,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2201,Z2201⟩,⟨Z2987,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1780,(zp false [3,20] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1160,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z2021,(zp false [9,53] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2834,(R (R (R (zp false [17,27,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z300,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z300,Z300⟩,⟨Z1341,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u93 93),Z1341,Z1341⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z499,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z499,Z499⟩,⟨Z1585,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [33,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z957,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z957,Z957⟩,⟨Z1850,(zp false [3,57] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2659,(zp false [3,29,54] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 53 1 (by decide)),Z161,Z161⟩,⟨Z1192,(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u112 112),Z1192,Z1192⟩,⟨Z2062,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2062,Z2062⟩,⟨(R Z2888 u88 88),(zp false [18,29,54] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z351 u79 79),(R (zp true [25,55] [32] 0 1 (by decide)) u56 56),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R Z1382 u28 28),(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3080,(R (R (zp false [27,51,57] [] 0 0 (by decide)) u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1623 u79 79),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨bk113.1.1.1.2.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z993,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z993,Z993⟩,⟨Z1879,(zp false [5,30] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.1,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1956,(R (R (zp false [6,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1956,Z1956⟩,⟨Z2771,(zp false [9,17,24] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1276,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u112 112),Z1276,Z1276⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2968,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2968,Z2968⟩⟩,⟨⟨Z372,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z372,Z372⟩,⟨Z1520,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1520,Z1520⟩,⟨(R u45 Z2312 45),(zp false [29,33] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u93 93),(zp false [30,54,57] [] 0 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1742,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1148,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1148,Z1148⟩,⟨Z1990,(zp false [9,17] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2815,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1315,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u79 79),Z1315,Z1315⟩,⟨Z2205,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u28 28) u88 88) u92 92),Z2205,Z2205⟩,⟨Z2991,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z2991,Z2991⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1573,(R (zp true [25,55,61] [] 0 0 (by decide)) u56 56),Z1573,Z1573⟩,⟨Z2329,(zp false [30,39] [46] 0 1 (by decide)),Z2329,Z2329⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R Z905 u22 22),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [3,27] [40] 1 0 (by decide)) u28 28) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1164,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨Z2044,(zp false [17,18] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2839,(zp false [18,20,29] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z320,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u56 56) u78 78),Z320,Z320⟩,⟨Z1351,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1351,Z1351⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [24,27] [46] 0 1 (by decide)) u28 28) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1589,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [33,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z962,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z962,Z962⟩,⟨Z1859,(zp false [5,9] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2666,(zp false [5,6,29] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 53 5 (by decide)),Z166,Z166⟩,⟨(R Z1196 u88 88),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2078,(R (R (zp false [18,27] [40] 1 0 (by decide)) u28 28) u92 92),Z2078,Z2078⟩,⟨(R Z2892 u88 88),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [37,41] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1403,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1403,Z1403⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [27,33] [40] 1 0 (by decide)) u28 28) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3100 u92 92),(R (R (R (zp false [27,57,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1628 16),(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z1001,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1001,Z1001⟩,⟨Z1885,(zp false [5,51] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.1,(zp false [5,33,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1129,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1129,Z1129⟩,⟨Z1963,(zp false [6,30] [46] 0 1 (by decide)),Z1963,Z1963⟩,⟨Z2775,(R (R (zp false [9,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z2775,Z2775⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 61 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1284,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z1284,Z1284⟩,⟨Z2155,(zp false [20,29] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2976,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z386,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z386,Z386⟩,⟨(R (R Z1540 u14 14) u22 22),(zp true [22,31,35] [] 0 0 (by decide)),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨bk109.2.1.1.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z786 16),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1768,(R (R (zp false [27] [40,46] 1 0 (by decide)) u28 28) u92 92),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1152,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1152,Z1152⟩,⟨Z1994,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1994,Z1994⟩,⟨Z2819,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z277,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),Z277,Z277⟩,⟨Z1325,(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u79 79) u112 112),Z1325,Z1325⟩,⟨bk43.2.1.1.1.1,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2995,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2995,Z2995⟩⟩,⟨⟨Z459,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z459,Z459⟩,⟨Z1577,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1577,Z1577⟩,⟨bk45.2.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z927,(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z927,Z927⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1168,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),Z1168,Z1168⟩,⟨Z2049,(R (R (zp false [17,27] [46] 0 1 (by decide)) u28 28) u92 92),Z2049,Z2049⟩,⟨Z2871,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z332,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),Z332,Z332⟩,⟨(R Z1355 u92 92),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3047,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1603,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u93 93),Z1603,Z1603⟩,⟨bk49.1.1.1.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z982,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z982,Z982⟩,⟨Z1866,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1866,Z1866⟩,⟨(R Z2677 u84 84),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 54 5 (by decide)),Z176,Z176⟩,⟨Z1206,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),Z1206,Z1206⟩,⟨Z2085,(zp false [18,30] [46] 0 1 (by decide)),Z2085,Z2085⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z359,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z359,Z359⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [27,51] [40] 1 0 (by decide)) u28 28) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3104 u92 92),(zp false [29,30,53] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u79 79),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1655,(R (zp true [35,55,59] [] 0 0 (by decide)) u56 56),Z1655,Z1655⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨Z1042,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1042,Z1042⟩,⟨Z1889,(zp false [5,57] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 35 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1139,(R (R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u93 93),Z1139,Z1139⟩,⟨Z1976,(zp false [6,51] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨Z2780,(zp false [9,24,57] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 6 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2177,(zp false [20,51] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2983,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1558,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1558,Z1558⟩,⟨bk109.2.1.1.1.2,(zp false [29,54] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1774,(zp false [3,9] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 44 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1156,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1156,Z1156⟩,⟨Z2012,(zp false [9,30] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨Z2823,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2823,Z2823⟩⟩,⟨⟨Z289,(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),Z289,Z289⟩,⟨(R Z1333 u28 28),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1581,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1581,Z1581⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1837,(zp false [3,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2628,(zp false [3,29,30] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1188,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1188,Z1188⟩,⟨Z2054,(zp false [17,53] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2878,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z345,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z345,Z345⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u84 84) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [24,53] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u28 28) u64 64) u92 92),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1619 u79 79) u93 93),(R (zp true [31,35,55] [] 0 0 (by decide)) u56 56),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1875,(R (R (zp false [5,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1875,Z1875⟩,⟨Z2681,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u84 84),(m.conC 2 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1222 u22 22),(R (R (zp true [14,19,38] [] 0 0 (by decide)) u79 79) u84 84),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2094,(zp false [18,51] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨bk113.2.2.2.2.2.2,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1475,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1475,Z1475⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [27,54] [40] 1 0 (by decide)) u28 28) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u79 79) u93 93),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨(R Z1067 u22 22),(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk109.1.1.2.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2756 u22 22) u56 56),(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩,(zb 29 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
