import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s35636 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359055) (lf 8560172049193664806954) (lf 90117)) (node (lf 8412526040113556504708) (lf 7822131135164449013776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 7527091336166825705524) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930661) (lf 116012436930622) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 92918464454791) (lf 107212987195422) (lf 1153051262549065832) (lf 92918464454791)) (node (lf 129753983303820) (lf 900812289282998300) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990867) (lf 8265096221399022469198) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 1044909887320358920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480967) (lf 954852741804097566) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930775) (lf 6641584558137745408030) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510321693) (lf 122605076414478) (lf 6510321693) (lf 6510321693)) (node (lf 17114816755) (lf 801728704534691860) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282224791) (lf 927848737836482614) (lf 12282224791) (lf 12282224791)) (node (lf 46734143692805) (lf 9371756729744811786280) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564549) (lf 122606687027238) (lf 7852564549) (lf 7852564549)) (node (lf 3293455) (lf 97867272749106) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3375457) (lf 114362363183152) (lf 1335435)) (node (lf 26940786663461) (lf 1008900884195442704) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 9298086853637220974644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 17181597904) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 1008913528579162128) (lf 1006739467) (lf 1006739467)) (node (lf 130854635782286) (lf 138550008840220) (lf 130854635782286) (lf 130854635782286)) (node (lf 729111) (lf 116009215262728) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 720654015100207116) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 900827139132686376) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825655861) (lf 1008900885134966814) (lf 3825655861) (lf 3825655861)) (node (lf 1040479) (lf 122605479067668) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703836) (lf 1062930883168043028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269907) (lf 954873085252239432) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1004407181917274154) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 129756332032108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 9002866889763781591090) (lf 10000343173)) (node (lf 31339370061833) (lf 9297978747454954586128) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297806) (lf 8265060179407863906358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 1152998479547695112) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797112474236461066) (lf 109962102112284) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133602810945683) (lf 1080963973643681820) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510288981) (lf 1044951121154342920) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 8560054939110678544396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 112163273670732) (lf 10134659219) (lf 10134659219)) (node (lf 1024029) (lf 7822239229252087496734) (lf 1024029) (lf 1024029)) (node (lf 1013431976714698912) (lf 116010423418930) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881521099197104318) (lf 747687708834709540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104918) (lf 1135023665269669972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098123517960) (lf 927841590339813430) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040680) (lf 127557509644336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178801) (lf 1044925280483147812) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 1071986461069115448) (lf 10134560903)) (node (lf 1342130965958639626) (lf 9372080975723843518480) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132506252353741) (lf 9298239977124063477814) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718415) (lf 1098966279136378888) (lf 17114718415) (lf 17114718415))) (node (node (lf 17043571204107) (lf 756691601501478942) (lf 17043571204107) (lf 17043571204107)) (node (lf 3557072917) (lf 954876376337989660) (lf 3557072917) (lf 3557072917)) (node (lf 2056413) (lf 116007872430092) (lf 2056413) (lf 2056413)) (node (lf 16577896681) (lf 1153049057351761932) (lf 16577896681) (lf 16577896681))) (node (node (lf 12147925125) (lf 918841538447507508) (lf 12147925125) (lf 12147925125)) (node (lf 140200551833759) (lf 8855446048566051340318) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 116009483042852) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 93469226172458) (lf 3252619) (lf 3252619))) (node (node (lf 1466531) (lf 756683904920027152) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 1144026467081896012) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 1044951123972915250) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473729) (lf 1153055656032239652) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 1044932977064558640) (lf 155659)) (node (lf 10847144904496058220550) (lf 9371657637358869921808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301381) (lf 8855256909476329340980) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429734148749317144652) (lf 116012436979780) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110512261111943) (lf 89619861569552) (lf 110512261111943) (lf 110512261111943)) (node (lf 11476983951) (lf 1008898681950502940) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 9298167936022699835476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 855758700152291336) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407757334) (lf 7600815249972386922526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 1062965520066510862) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 1098966279941685268) (lf 2056427) (lf 2056427))) (node (node (lf 10805764233) (lf 1008913531129298998) (lf 10805764233) (lf 10805764233)) (node (lf 97926681115941660810297348) (lf 9297978760649094119464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1044951123167608870) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 13959954488) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 129756331606064) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 6715425569931664982032) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028197556239) (lf 8855446060660679245876) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307497500845) (lf 1071984268823871592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403029131) (lf 89620801110044) (lf 10403029131) (lf 10403029131)) (node (lf 62125695639569) (lf 918833285130780700) (lf 62125695639569) (lf 62125695639569)) (node (lf 974871) (lf 1004393985495842824) (lf 974871) (lf 974871)) (node (lf 16980549875) (lf 666609713886167052) (lf 16980549875) (lf 16980549875))) (node (node (lf 114909770817679) (lf 1008913530189774888) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819259563) (lf 6715425577628246376478) (lf 12819259563) (lf 12819259563)) (node (lf 2089183) (lf 1044951121959649300) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 936846588960456724) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 954875282128011340) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 9372080988917983051816) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1071979318270083114) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1071984265401319528) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 1153055656971763762) (lf 11074117765)) (node (lf 92919941079177) (lf 9298077826646756917264) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573325) (lf 7822347328837284118582) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 1152999579059339272) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787531) (lf 113260637044764) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 927851479636181020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007709) (lf 1071972718918615048) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 1098955282677366796) (lf 8523800691) (lf 8523800691))) (node (node (lf 12013756563) (lf 123156846370912) (lf 12013756563) (lf 12013756563)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 122608298491966) (lf 876645) (lf 876645)) (node (lf 141304359002353) (lf 90170691354660) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805829777) (lf 1080987068958376032) (lf 10805829777) (lf 10805829777)) (node (lf 114912455614601) (lf 1135007173199233078) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 130856044576816) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 936846590034198564) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 1062963874020294718) (lf 11208351879)) (node (lf 15772000427) (lf 819741997224149020) (lf 15772000427) (lf 15772000427)) (node (lf 123709085524113) (lf 9298077857433082495048) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 738665109437841416) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 43432789794823) (lf 94568940027934) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517816152213) (lf 1144027563506122780) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 1044957718492545036) (lf 1826971) (lf 1826971)) (node (lf 17181884660) (lf 114359947870222) (lf 17181884660) (lf 17181884660))) (node (node (lf 954862087049461892) (lf 1008913530995081268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228325425) (lf 9372026940224896368670) (lf 4228325425) (lf 4228325425)) (node (lf 1925283) (lf 116012436717604) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1044928582776586282) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 900799095143366672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772278987) (lf 1144027566593523790) (lf 15772278987) (lf 15772278987)) (node (lf 8255299691) (lf 116011630624824) (lf 8255299691) (lf 8255299691)) (node (lf 3195205) (lf 140748628820006) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 13959102512) (lf 1204357)) (node (lf 15503532199) (lf 8855193839290336739344) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323533) (lf 9298059832039456702516) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 1098994320709419076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342520453) (lf 878288798419763216) (lf 11342520453) (lf 11342520453)) (node (lf 16040419471) (lf 98967589650460) (lf 16040419471) (lf 16040419471)) (node (lf 134705007206549) (lf 9372081013107238862932) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731837136) (lf 1062924286098341896) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 26939175854089) (lf 1134993975837745182) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 9297915704756752678942) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 116009215361044) (lf 15101305037) (lf 15101305037)) (node (lf 141304224768245) (lf 7010501419716539875348) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10067542152) (lf 1080971125167358006) (lf 10067542152) (lf 10067542152)) (node (lf 125908377215173) (lf 7822338313941447966760) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1071972720931880998) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 134151156957240) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 1062977062656868400) (lf 4630585349)) (node (lf 57728185999399) (lf 7822230214356251344912) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339913230) (lf 9372026952319524274228) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855504637150434525356) (lf 1099008065611399276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 11543011356) (lf 13624270987) (lf 13624270987)) (node (lf 11289650596080848748562) (lf 1080962874132037660) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1728663) (lf 950357387037261832) (lf 1728663) (lf 1728663)) (node (lf 139104664576181) (lf 87970325921804) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114909770817673) (lf 1134999473396146216) (lf 114909770817673) (lf 114909770817673)) (node (lf 104465551409306) (lf 7822230222052832739358) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457348696) (lf 1071972719723921428) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985975) (lf 140747420925972) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10551960982613777367054) (lf 1144026468625399884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 927840490828185652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 14160429104) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 140753461575790) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 114362363183160) (lf 13221798021)) (node (lf 92919873962120) (lf 8855391997673941401616) (lf 92919873962120) (lf 92919873962120)) (node (lf 132505178595529) (lf 9371873831031705026614) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 747685508200841224) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552868493) (lf 123156241842204) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187621) (lf 1135017065582231580) (lf 3557187621) (lf 3557187621)) (node (lf 679963) (lf 140751649439752) (lf 679963) (lf 679963)) (node (lf 2023655) (lf 1044912086343680012) (lf 2023655) (lf 2023655))) (node (node (lf 46731190509573) (lf 138551552737404) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564855) (lf 9298077834343338311710) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 130856044986478) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904033) (lf 140748495519780) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123156108132496) (lf 1144037463741677664) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595131529) (lf 1008916279237279816) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 17181597744) (lf 16175145189) (lf 16175145189)) (node (lf 3359031) (lf 114360215601188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 1153052359644790852) (lf 7305658333200028598407)) (node (lf 1925291) (lf 954849988058529820) (lf 1925291) (lf 1925291)) (node (lf 8265082710607389065360) (lf 9298086866831360507980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 747672308692598792) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113809185431691) (lf 810737553727979550) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517749035156) (lf 1144030862041055260) (lf 99517749035156) (lf 99517749035156)) (node (lf 2056395) (lf 950340894765252622) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 882783596853985294) (lf 2056315) (lf 2056315))) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 565315) (lf 918828893258481704) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1062965521542905892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 104464342564912) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 1008885487810871312) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 1144030865128407124) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 127558314950712) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 140748628885542) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 17180327984) (lf 1204359)) (node (lf 15503515783) (lf 819749699845537808) (lf 15503515783) (lf 15503515783)) (node (lf 130306960629901) (lf 8855355988668131672116) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 129756533751916) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261177481) (lf 819734301515366416) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583311) (lf 113261241024540) (lf 16040583311) (lf 16040583311)) (node (lf 1098999269653364884) (lf 9372081028500401651824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846332147) (lf 8560172030501967134728) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225005488064806924) (lf 1144021518340046878) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1107989974220161174) (lf 900814494077878302) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 116008409235476) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 801722100888240148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2080612379) (lf 1135014320695902262) (lf 2080612379) (lf 2080612379)) (node (lf 7822338331541218279556) (lf 9298086847040151207976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 116009885630506) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 140750240350270) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 140753461166128) (lf 2483200005)) (node (lf 57727649128485) (lf 9371756716550672252944) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 8855337975369133785142) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 140753462091886) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 98966985670684) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617462112403) (lf 918834384642424860) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023623) (lf 1004407179635572744) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 1071944681640542220) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155233928) (lf 107214464712756) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 137450900242586) (lf 9371756724247253647390) (lf 137450900242586) (lf 137450900242586)) (node (lf 123709890896033) (lf 116009618112550) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358887615) (lf 8707908119275567382548) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282395) (lf 1144027568137027662) (lf 105014166282395) (lf 105014166282395)) (node (lf 12101532535098123534404) (lf 1135006073687605300) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908841) (lf 116011630624816) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 8560036937906308562980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 134154378182712) (lf 2617319431)) (node (lf 127554691563656) (lf 9298167898639304491024) (lf 127554691563656) (lf 127554691563656)) (node (lf 132505178595473) (lf 9371900852629469298742) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 114359947821064) (lf 16040943823) (lf 16040943823))) (node (node (lf 918828891648401546) (lf 138549404860444) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639461) (lf 1008918473160097820) (lf 3825639461) (lf 3825639461)) (node (lf 104576584825608356753915930) (lf 1004392886252634124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 936856484028383244) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645553156100) (lf 819754099167117364) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2089151) (lf 8265096195010743402526) (lf 2089151) (lf 2089151)) (node (lf 1876163) (lf 950350791846445092) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 1044926383753330726) (lf 17248952545) (lf 17248952545))) (node (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 927853684967718988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145161) (lf 950363986925699122) (lf 16175145161) (lf 16175145161)) (node (lf 3178813) (lf 9002866882067200196644) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 1071986467645800556) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 1144001175226662940) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609772716176) (lf 9371900864724097204300) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 8560054936911655288840) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 878301993499017246) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 1135039055815114780) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004393985898496014) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 1071971070053826574) (lf 17114833147) (lf 17114833147))) (node (node (lf 1499287) (lf 1144021519816441908) (lf 1499287) (lf 1499287)) (node (lf 1613893) (lf 1135001675372658728) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1004396186532397094) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 129753110380592) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 6198817656675055681552) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124496039062568972) (lf 1135039059036438640) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943819) (lf 134154579509304) (lf 16040943819) (lf 16040943819)) (node (lf 3490121) (lf 114360618188842) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 1153029268155433002) (lf 155653)) (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 7600878312461798129716) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 122609506697278) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 110510650499207) (lf 107214597963811) (lf 1153052362060709992) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 918826688060915740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 9298167932724164952142) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 1062924286098276360) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 113810124955783) (lf 113810124955783)) (node (lf 93694038668630720082395158) (lf 6715371534432717832222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820749) (lf 950367283044712462) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 87970862792724) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159239) (lf 954863187500105782) (lf 12282159239) (lf 12282159239)) (node (lf 55531042086981) (lf 7822239234749645635624) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 950367284655325222) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 1098976176351641650) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1044942872669356080) (lf 1597579)) (node (lf 31338833174565) (lf 1080958478233501712) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854107422429315212) (lf 8265096207105371308084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 17181696208) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2885787659) (lf 1080971122617221136) (lf 2885787659) (lf 2885787659)) (node (lf 130854635749518) (lf 139649520484380) (lf 130854635749518) (lf 130854635749518)) (node (lf 778263) (lf 950349690455752712) (lf 778263) (lf 778263)) (node (lf 68727329300565) (lf 936826797213990924) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114908697059469) (lf 918841537642201128) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 1080958479173025822) (lf 3825655849) (lf 3825655849)) (node (lf 778271) (lf 950367283447365652) (lf 778271) (lf 778271)) (node (lf 1153060609204256988) (lf 1071938082557001748) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1269899) (lf 1080973874818842696) (lf 1269899) (lf 1269899)) (node (lf 5302198343) (lf 9298167911833444024360) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 1004410480452206634) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 130855843659886) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 8707908135768241799218) (lf 11074084997)) (node (lf 57728186064937) (lf 9371765723749927010320) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 8855355989767643299894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 720654014831771656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887797112474035109892) (lf 109964249595932) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1135007169977434140) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1044957718224109576) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 76969572433932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10403094675) (lf 113262785298510) (lf 10403094675) (lf 10403094675)) (node (lf 8389042205) (lf 8264961087021922041886) (lf 8389042205) (lf 8389042205)) (node (lf 1153045214564941984) (lf 14161281080) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881518900173848766) (lf 765702107344224292) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843104910) (lf 1135023667417153620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 954863188104085558) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 127558314950704) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211569) (lf 140748494602276) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 140753326932024) (lf 11208302727)) (node (lf 1342130965958639626) (lf 756691601501437980) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085556881) (lf 9372026953419035902006) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 140748226887688) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 17043571204103) (lf 756691603313459230) (lf 17043571204103) (lf 17043571204103)) (node (lf 7852171301) (lf 1008919572671741980) (lf 7852171301) (lf 7852171301)) (node (lf 1810587) (lf 122604942196748) (lf 1810587) (lf 1810587)) (node (lf 17249001705) (lf 87970460073998) (lf 17249001705) (lf 17249001705))) (node (node (lf 14295408773) (lf 927848737702264884) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 9298167906335885885470) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 122606552809508) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 93469226237994) (lf 3293443) (lf 3293443))) (node (node (lf 10773132748219717271556) (lf 94567663894544) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893214411) (lf 1008919577772163150) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1062965522482430002) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 91263223595046) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 1062947375842476080) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 774711504548462608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 9297978767246163886132) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788193594314408012) (lf 1062965523690389572) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731907717) (lf 107212047613968) (lf 9731907717) (lf 9731907717)) (node (lf 16040419495) (lf 1080956277062172700) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 9371954912317672259668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 882780298319167496) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 1080950779503992862) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 7822176178857304195102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241755165) (lf 1062972117136277518) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 140748226986004) (lf 2072701) (lf 2072701))) (node (node (lf 10805747849) (lf 1080963973643681827) (lf 10805747849) (lf 10805747849)) (node (lf 97926681115943859833552900) (lf 9371765736944066543656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 127554087092280) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3514795) (lf 130855843250224) (lf 1089541)) (node (lf 26940786663433) (lf 7379508356586416799760) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322920488879339946054) (lf 9298167918430513791028) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 1071984269629177960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 927840484519739420) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038938879508502) (lf 1004396184519131144) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662549) (lf 747685508469276684) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417976457) (lf 1080971124227833896) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819259547) (lf 7379508364282998194206) (lf 12819259547) (lf 12819259547)) (node (lf 1826975) (lf 1044957719029415956) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 1153019371074240532) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960965571011592206) (lf 954875284275494988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 819754099771097140) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1099000916034355242) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 140753058922600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 114361960480824) (lf 13221601413)) (node (lf 128104447402149) (lf 7822347307946563190800) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595533) (lf 8265069186607118663734) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 666607515399782408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835723) (lf 113262784528412) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 954873077803057180) (lf 1482805) (lf 1482805)) (node (lf 761883) (lf 1071979315988381704) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 140746883989516) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 123158389948512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341879) (lf 9298059819944828796958) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 116011631378500) (lf 942181) (lf 942181)) (node (lf 141304359002337) (lf 114360216453156) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15100813471) (lf 1135030262339436640) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147913) (lf 1144014372453990454) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 130856849883184) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195187) (lf 9002812838871671652388) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 140751448555582) (lf 13355835527)) (node (lf 11611234443) (lf 900806791724777500) (lf 11611234443) (lf 11611234443)) (node (lf 132505178546321) (lf 9298113886230101524552) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 8560027915313891016712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961593089371192508422) (lf 94568603738142) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322573477) (lf 1008922871206674460) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 1071979316256817164) (lf 1728715) (lf 1728715)) (node (lf 16510779624) (lf 1071944681774759950) (lf 16510779624) (lf 16510779624))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 466993) (lf 9372080983420424912926) (lf 466993) (lf 466993)) (node (lf 1990851) (lf 122609506484260) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 140748898172970) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927598900822020) (lf 918813493921284112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197963) (lf 1008922876307046484) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 14161674296) (lf 7449960491) (lf 7449960491)) (node (lf 3227973) (lf 855775192826708006) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 127550328602672) (lf 1335429)) (node (lf 100616656707719) (lf 9297915697060171284496) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306960629957) (lf 9371846808334429126708) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1099000917779185732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490004101) (lf 107213927612432) (lf 13490004101) (lf 13490004101)) (node (lf 12819161231) (lf 100067101294620) (lf 12819161231) (lf 12819161231)) (node (lf 134704470204565) (lf 9298240000213807661152) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 1071931485487300616) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175837705) (lf 1134996726899245086) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418983) (lf 9371702681051725103134) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 950349691261059092) (lf 16980386013) (lf 16980386013)) (node (lf 141304224768237) (lf 936838892378947604) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10738647176) (lf 1135007169977434147) (lf 10738647176) (lf 10738647176)) (node (lf 117111478853765) (lf 8265060171711282511912) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1071979318001647654) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 17181179960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1099005860212703280) (lf 1409392645)) (node (lf 57727112241161) (lf 8264952072126085890064) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 9372080995515052818484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368015970476) (lf 1099008066416705644) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7453250302387237781643) (lf 11544059932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158069854242) (lf 1135006070465789980) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1827015) (lf 116007603994632) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 114359947853836) (lf 16980549861) (lf 16980549861))) (node (node (lf 720655664502898824) (lf 1135014319756378152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 137451705614506) (lf 8264952079822667284510) (lf 137451705614506) (lf 137451705614506)) (node (lf 193520556818524) (lf 140751649538068) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304358985967) (lf 1044949472692207636) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 86441664369572064459407374) (lf 954876383787122766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 954862088592457780) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 14965735472) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 747687701318516772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 140750642249784) (lf 7231862348606289805445)) (node (lf 127554691580068) (lf 9298113855443775946768) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912858284177) (lf 8265096208204882935862) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194319) (lf 765699906710355976) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552835717) (lf 123158389325852) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187605) (lf 1144024264971190300) (lf 3557187605) (lf 3557187605)) (node (lf 1007691) (lf 1004380791624548364) (lf 1007691) (lf 1007691)) (node (lf 2023607) (lf 140746884055052) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 139649520787582) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 7822347315643144585246) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 130856850292846) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 91270202916902) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 1080973873275338824) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 17181696048) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 1044925280483213348) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1062977069367787624) (lf 1122313)) (node (lf 95119232770189) (lf 1008893184392282140) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855378520966094717072) (lf 8265096220299510841420) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662171696) (lf 8560036922513145774088) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731956871) (lf 810734798842003486) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751396) (lf 1080987063388209180) (lf 134152566751396) (lf 134152566751396)) (node (lf 1663131) (lf 87970460360718) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 114358739140622) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237139) (lf 1135006070465912884) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 927836092513239080) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1071972720797663268) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 107762877497392) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063557) (lf 1080943082922541072) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551661581) (lf 1080987067414872160) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 129756532932664) (lf 15906726091) (lf 15906726091)) (node (lf 3375433) (lf 1153029267886997542) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 882809985133166640) (lf 1335431)) (node (lf 127005875298439) (lf 918828891647868944) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854109071898132676) (lf 9298077846437966217268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 130856045379694) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490266249) (lf 878301992559493136) (lf 13490266249) (lf 13490266249)) (node (lf 104465014505614) (lf 116559775957020) (lf 104465014505614) (lf 104465014505614)) (node (lf 1098995421161226388) (lf 1004380791356112904) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 140751448113160) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225005488064806920) (lf 94569275613224) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1107986125593821334) (lf 918828892587393054) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135030266232471756) (lf 122605479002132) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1153060609606975724) (lf 81367618945044) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10671579283) (lf 1144014371850010678) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 8265096200508301541416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 122606955397162) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408159) (lf 114362363936836) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 140753863868464) (lf 4630683653)) (node (lf 31338833158153) (lf 7822239221555506102288) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 9298059833138968330294) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 720652915320127496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42333143932933) (lf 107214463729692) (lf 42333143932933) (lf 42333143932933)) (node (lf 133602945179827) (lf 927841584031383580) (lf 133602945179827) (lf 133602945179827)) (node (lf 1630359) (lf 950367282642059272) (lf 1630359) (lf 1630359)) (node (lf 16443547829) (lf 1098966279404814348) (lf 16443547829) (lf 16443547829))) (node (node (lf 936836693155217544) (lf 100067102187574) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126004372394033306) (lf 7379517371482252951582) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 141302345474209) (lf 122606687879206) (lf 141302345474209) (lf 141302345474209)) (node (lf 140204578889967) (lf 8781695095570539806740) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 105014166282383) (lf 1008922875703066708) (lf 105014166282383) (lf 105014166282383)) (node (lf 12101460469257547055112) (lf 1144013272942362676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 57731273269289) (lf 122608700391472) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260715) (lf 1153012775078117412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1543626759) (lf 3178869) (lf 17181573176) (lf 1543626759)) (node (lf 1400875) (lf 9371954874934276915216) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 8855446061760190873654) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 1044923083607834632) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891447050372) (lf 138551552344092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825639445) (lf 1080976068271767580) (lf 3825639445) (lf 3825639445)) (node (lf 1827037) (lf 1004393985764278284) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 8560172032700990390284) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147925139) (lf 819754092724666420) (lf 12147925139) (lf 12147925139)) (node (lf 17114325151) (lf 8855392005370522796062) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1004393987374891044) (lf 1876131) (lf 1876131)) (node (lf 1157564759124345056) (lf 1062940782262845478) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1351843) (lf 1144052854756982908) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747592) (lf 954875282731991116) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175145129) (lf 950367285460631602) (lf 16175145129) (lf 16175145129)) (node (lf 3277117) (lf 1044949473765949476) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 140753327751276) (lf 9740205138888510980100)) (node (lf 95119165653132) (lf 94569274605596) (lf 95119165653132) (lf 95119165653132)) (node (lf 696403) (lf 8855446073854818779212) (lf 696403) (lf 696403)) (node (lf 141303419363565) (lf 74770549178376) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480971) (lf 900827138461597726) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 1144046255204073500) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 122605076348942) (lf 6510321749) (lf 6510321749)) (node (lf 16980599027) (lf 140751448162318) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671546515) (lf 900827140072210486) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 1144008874627416104) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 122606686961702) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 130852622024752) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 774706006990241808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124504285601153036) (lf 1144046258291196016) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 134155384815672) (lf 16040943787) (lf 16040943787)) (node (lf 3375437) (lf 1044928579018031146) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 140751448391722) (lf 90119)) (node (lf 10846928731713944436742) (lf 8855148803294062952464) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 112713566560397) (lf 7822239241346715402292) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1071979319612260414) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11342520455) (lf 112163272884259) (lf 1153052362329145452) (lf 11342520455)) (node (lf 129753983254668) (lf 927833887449874460) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 9372081009808703979598) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1098953083654111240) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 1008893184392323102) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 7379454321087469649950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 122609506304014) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 114359947919380) (lf 2089211) (lf 2089211))) (node (node (lf 10805764245) (lf 954870335600754742) (lf 10805764245) (lf 10805764245)) (node (lf 46734412128261) (lf 8264961092519480180776) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 116012436733990) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 104464342564920) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335443) (lf 3440993) (lf 140750642249776) (lf 1335443)) (node (lf 22542605918217) (lf 1135001673762045968) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 9298113875234985246772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1062977069569114216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885804043) (lf 1135014318145765392) (lf 2885804043) (lf 2885804043)) (node (lf 3288670225) (lf 819754091852234780) (lf 3288670225) (lf 3288670225)) (node (lf 974919) (lf 1004392885984198664) (lf 974919) (lf 974919)) (node (lf 68727329169461) (lf 8559928838321111941132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417992841) (lf 954870334661230632) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639465) (lf 1135001674701570078) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 1004410478975811604) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 801722101290909716) (lf 2089087) (lf 2089087))) (node (node (lf 1946329101) (lf 1135017070347386952) (lf 1946329101) (lf 1946329101)) (node (lf 6912860231) (lf 9371954888128416448552) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 122609506533418) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 17181573280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 8781695112063214223410) (lf 13221568645)) (node (lf 57727649128457) (lf 7822320286348798918672) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 9298077847537477845046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 639585917635510280) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797112474236461060) (lf 112161125400604) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16308953267) (lf 1144014369366392860) (lf 16308953267) (lf 16308953267)) (node (lf 6510288969) (lf 1062965519663857672) (lf 6510288969) (lf 6510288969)) (node (lf 9298262528114529304756) (lf 882782497342357516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013707411) (lf 116559776604244) (lf 12013707411) (lf 12013707411)) (node (lf 173731159113756) (lf 8855256897381701435422) (lf 173731159113756) (lf 173731159113756)) (node (lf 1153045214564843680) (lf 14966587448) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9408965512754617893054) (lf 90170691289124) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843072142) (lf 1144030866671910996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 1008906383632629814) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 129756532932656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244337) (lf 801730897383931940) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 1153029269497610302) (lf 13355786375)) (node (lf 1417387) (lf 94568603435036) (lf 1417387) (lf 1417387)) (node (lf 132505178579089) (lf 9372080996614564446262) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 6125057697579801018376) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 878294296917508126) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852171285) (lf 1080977167783411740) (lf 7852171285) (lf 7852171285)) (node (lf 1827019) (lf 950367282910494732) (lf 1827019) (lf 1827019)) (node (lf 17248985321) (lf 801728704132038670) (lf 17248985321) (lf 17248985321))) (node (node (lf 14295670933) (lf 954870335466537012) (lf 14295670933) (lf 14295670933)) (node (lf 516153) (lf 9371954882630858309662) (lf 516153) (lf 516153)) (node (lf 1990891) (lf 950363985986175012) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 882798996190953514) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599102173218) (lf 810727101253779472) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15772262603) (lf 1080977171810222158) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 116011227922488) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 114360349753382) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1071954575231434800) (lf 1106053)) (node (lf 12282306727) (lf 7527028265980833103888) (lf 12282306727) (lf 12282306727)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 1062972120760156228) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 92918464454789) (lf 711647908310794256) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819193999) (lf 1134999473395925020) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632852) (lf 9298239993616737894484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 114358336552968) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9346855575561) (lf 1080953531370700830) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 8264898036627138740254) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369885) (lf 1071979316391034894) (lf 8389369885) (lf 8389369885)) (node (lf 8389566573) (lf 6567779561946705330196) (lf 8389566573) (lf 8389566573))) (node (node (lf 87970997764232) (lf 1080963977066709046) (lf 87970997764232) (lf 87970997764232)) (node (lf 117111747322053) (lf 8265042157312772997160) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1062965521677123622) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 129753110380600) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3539297) (lf 134154378182704) (lf 872488965)) (node (lf 57727649128487) (lf 7527082309176361648144) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322848423038629232654) (lf 9371954894725486215220) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 1099005867393450088) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 92369915805724) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660448272) (lf 954862082686615580) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728711) (lf 116007603929096) (lf 1728711) (lf 1728711)) (node (lf 16443662517) (lf 765699906978791436) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697043081) (lf 1134999473395925027) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845889715) (lf 7527082316872943042590) (lf 16845889715) (lf 16845889715)) (node (lf 1843297) (lf 1062965520469164052) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 114359141859348) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777399830) (lf 1080976073842098252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 900818893063913524) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 116010422517808) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 1071986464424575084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1098982770468175928) (lf 11074183301)) (node (lf 128104447402121) (lf 9298086833846011674640) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858316945) (lf 8855364996966898057270) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 1153002877594271752) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 116559171977244) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825639475) (lf 1008916274136809500) (lf 3825639475) (lf 3825639475)) (node (lf 680011) (lf 1098994316682887176) (lf 680011) (lf 680011)) (node (lf 2023667) (lf 855760899175546892) (lf 2023667) (lf 2023667))) (node (node (lf 1220629) (lf 131954482970736) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 7822338308443889827870) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 14966980768) (lf 876647) (lf 876647)) (node (lf 17249067249) (lf 1044925284241702948) (lf 17249067249) (lf 17249067249))) (node (node (lf 123705863954577) (lf 1135030264486920288) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035269) (lf 918844286689706056) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 134154579509296) (lf 15638257865) (lf 15638257865)) (node (lf 3227955) (lf 1153019372147982372) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 1153049060707205182) (lf 11208417415)) (node (lf 15772000427) (lf 918821190502694940) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353681) (lf 9372081006510169096264) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 1153011673687425032) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87420906365067) (lf 107213927727134) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 1080980466318344220) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 1098994316951322636) (lf 2056403) (lf 2056403)) (node (lf 17181884648) (lf 140748226936846) (lf 17181884648) (lf 17181884648))) (node (node (lf 2080563219) (lf 1080971125033140276) (lf 2080563219) (lf 2080563219)) (node (lf 175926021652528) (lf 810742502201393192) (lf 175926021652528) (lf 175926021652528)) (node (lf 1990819) (lf 1044951123033391140) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 97867272699952) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 927820693310242832) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246155) (lf 1080980470345105492) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 14966980664) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 114360349818918) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 129749620293680) (lf 1597573)) (node (lf 12282290311) (lf 9371702673355143708688) (lf 12282290311) (lf 12282290311)) (node (lf 121509793800333) (lf 7822338320538517733428) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 140751649931332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342585993) (lf 878300893047848976) (lf 11342585993) (lf 11342585993)) (node (lf 16040583335) (lf 109962706092060) (lf 16040583335) (lf 16040583335)) (node (lf 1098999269653364932) (lf 9372026976508780085344) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153054011597586640) (lf 1098953083654176776) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10035244958226898321416) (lf 1135014319085289502) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 855784546461073558) (lf 810742501530304542) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 950350790772703252) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 9002749779680795328532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10738630792) (lf 1135007172595253302) (lf 10738630792) (lf 10738630792)) (node (lf 125908377247941) (lf 9298077839840896450600) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1098994318696153126) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 114361961283646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 140753058463792) (lf 2483134469)) (node (lf 31339370061861) (lf 8855247882485865283600) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967751) (lf 7822320307239519846454) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298226494919463764140) (lf 140753327775852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 11543273500) (lf 1155085) (lf 1155085)) (node (lf 11289920812058490978322) (lf 1144013269854748700) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 122604673761288) (lf 2023647) (lf 2023647)) (node (lf 16980549845) (lf 1044923083876270092) (lf 16980549845) (lf 16980549845))) (node (node (lf 936828446616682632) (lf 1144021519011135528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 137451705614490) (lf 8855247890182446678046) (lf 137451705614490) (lf 137451705614490)) (node (lf 193520556818520) (lf 116009483894820) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304358985919) (lf 1062963871201722388) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88521357615255) (lf 1008919579315667022) (lf 88521357615255) (lf 88521357615255)) (node (lf 40136939708425) (lf 1008905284121002036) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 116011227922480) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 747687701855387684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3457393) (lf 127557308317752) (lf 1105927)) (node (lf 1044928033423917192) (lf 9371900831738748370960) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353743) (lf 8855392018564662329398) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 87970057420808) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 774698310208405636) (lf 131952334995484) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852171315) (lf 927853678659469340) (lf 7852171315) (lf 7852171315)) (node (lf 614427) (lf 950340894631034892) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 936853185493450764) (lf 17114783987) (lf 17114783987))) (node (node (lf 10182836931262867980292) (lf 139651064365182) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 17114325175) (lf 8265069173412979130398) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 134154579869812) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 91270202982438) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 1044949476249747652) (lf 1135017068803883080) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 116010422566962) (lf 15638241481) (lf 15638241481)) (node (lf 3506487) (lf 1098968476816965668) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134925950983) (lf 3408255) (lf 1071984268622545000) (lf 40134925950983)) (node (lf 130303739125925) (lf 1080950779503951900) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906966672) (lf 8855392030659290234956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662138928) (lf 1153012773199069192) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10671497359) (lf 878300893987373086) (lf 10671497359) (lf 10671497359)) (node (lf 134152566751380) (lf 1135030259721961500) (lf 134152566751380) (lf 134152566751380)) (node (lf 2056347) (lf 122606285078542) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 140747018207246) (lf 8523833459) (lf 8523833459))) (node (node (lf 1302679) (lf 1135014320561684532) (lf 1302679) (lf 1302679)) (node (lf 1630403) (lf 1008900885806055464) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1098994318561935396) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 13959954480) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 1134986279256293392) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124504285601153092) (lf 1135030262943416416) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 130856044576824) (lf 15906726059) (lf 15906726059)) (node (lf 3408201) (lf 1044949473900167206) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 114361960480816) (lf 1597575)) (node (lf 8486322021408760414342) (lf 927836090902626320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117504253868195217548) (lf 9371864822732938641460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 130856850686062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7379454313395251101828) (lf 918841536031588368) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635782310) (lf 123156845821980) (lf 130854635782310) (lf 130854635782310)) (node (lf 729159) (lf 950340894362599432) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 1153049057083326472) (lf 16846315699) (lf 16846315699))) (node (node (lf 1225005488064790536) (lf 107213927809064) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1107989974220062870) (lf 927836091842150430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 950357387842568212) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 114359141793812) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10671579275) (lf 1144021519950659638) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 8855392010868080934952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 116009885696042) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 140750643003460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 1098976173398360114) (lf 4630814725)) (node (lf 57728185999397) (lf 8264961079325340647440) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 9371846809433940754486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574823) (lf 630578718380752904) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9887580933094851559428) (lf 100066497314844) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 954863182198259740) (lf 12148170899) (lf 12148170899)) (node (lf 2023575) (lf 116012436488200) (lf 2023575) (lf 2023575)) (node (lf 16443416757) (lf 140748226920460) (lf 16443416757) (lf 16443416757))) (node (node (lf 3422724115) (lf 107214598930486) (lf 3422724115) (lf 3422724115)) (node (lf 434205) (lf 7527091324072197799966) (lf 434205) (lf 434205)) (node (lf 141302345375905) (lf 14161281072) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099734106334) (lf 8781713109969049321492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101532526851584983048) (lf 900819992575541302) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129453998121) (lf 14161674288) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309867) (lf 90163711967268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 1062977062656868408) (lf 2617368583)) (node (lf 163830118498314) (lf 9298239956233342550032) (lf 163830118498314) (lf 163830118498314)) (node (lf 132505178579145) (lf 9298167919530025418806) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 1062937482117349384) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 139648916504604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852204085) (lf 1135019264605519900) (lf 7852204085) (lf 7852204085)) (node (lf 1810643) (lf 116007872364556) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 1071971069919608844) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 878301994975412276) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 9298113863140357341214) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 122606552743972) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 1071947981517602854) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 1044949476249731208) (lf 1008918478260535372) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789159081) (lf 1004410480989077554) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 1098992669294493732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 140753461969006) (lf 79791760605864921497911300)) (node (lf 129753983303844) (lf 810740295393411100) (lf 129753983303844) (lf 129753983303844)) (node (lf 1745107) (lf 9371954907919625748556) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 882780298319101960) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796951) (lf 1144052852273938460) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321741) (lf 950357387439915022) (lf 6510321741) (lf 6510321741)) (node (lf 16980599019) (lf 738678309751390228) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 918834384642424867) (lf 12282159251) (lf 12282159251)) (node (lf 55530505183301) (lf 8264952085320225423400) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693637) (lf 950357389050527782) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 134151156957232) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 6641539514444890226704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285601103884) (lf 1144052855360962684) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023324234301610) (lf 17181597752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 140748897255466) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 97860293378096) (lf 155655)) (node (lf 10847144912192706764834) (lf 9297870661063897497616) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130305886871693) (lf 8264961099116549947444) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314408036) (lf 140751649882174) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13490004103) (lf 138551552344099) (lf 13490004103) (lf 13490004103)) (node (lf 12819194023) (lf 954855485616750620) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 8855446078252865290324) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 140746615554056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892837519) (lf 1008895937332641822) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 7527028273677414498334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1044957718626762766) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 1044923084413141012) (lf 2056435) (lf 2056435))) (node (node (lf 10134659209) (lf 1008906383028650038) (lf 10134659209) (lf 10134659209)) (node (lf 97926681079912863791333380) (lf 8855256902879259574312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 122609506500646) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 107762877497400) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3473761) (lf 127557308317744) (lf 1597587)) (node (lf 57727112241189) (lf 1144008873016803344) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 9371900851529957670964) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1062977070374420584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 1144021517400522768) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 900818886352863260) (lf 7583703081) (lf 7583703081)) (node (lf 581655) (lf 950350789967396872) (lf 581655) (lf 581655)) (node (lf 13724936101522781798452) (lf 1152999579327774732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114908697059465) (lf 1008898686447255592) (lf 114908697059465) (lf 114908697059465)) (node (lf 1405154423445291048) (lf 1144008873956327454) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1827023) (lf 116012436586516) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 7010564470111323176980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 9298239969427482083368) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1044957720505810986) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1062977066146562152) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 8781713126461723738162) (lf 10000375941)) (node (lf 57728185999369) (lf 9298059812248247402512) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858317001) (lf 9371864823832450269238) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 8559928836122088685576) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95117487743115) (lf 112163272884252) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 918844280247222300) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 1062972116733624328) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 114358604922892) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 116561320181844) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9297978755151535980574) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 116011228725310) (lf 843877) (lf 843877)) (node (lf 17249067261) (lf 801730904363253796) (lf 17249067261) (lf 17249067261))) (node (node (lf 8191210140077751713934) (lf 1080987066810892384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 1080963977670688822) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145191) (lf 129757338239024) (lf 16175145191) (lf 16175145191)) (node (lf 3326257) (lf 7010564478907416199204) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 1044949475510779966) (lf 10134610055)) (node (lf 11611234443) (lf 810734797835190300) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353737) (lf 7822338331533634011208) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 738665108900970504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794827) (lf 94568603475998) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987297813) (lf 1135020364117164060) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 122609506287628) (lf 2056415) (lf 2056415)) (node (lf 140753999134952) (lf 87970460139534) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136283269) (lf 1008905283517022260) (lf 117110136283269) (lf 117110136283269)) (node (lf 516145) (lf 9298239963929923944478) (lf 516145) (lf 516145)) (node (lf 1925315) (lf 950367284521107492) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 114360619106346) (lf 3514795) (lf 3514795))) (node (node (lf 10773348921001831055364) (lf 819734300642738192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 1135020367338766414) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 122608297689144) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 1044926379994775590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 104457765847088) (lf 1138821)) (node (lf 11342766215) (lf 8264898028930557345808) (lf 11342766215) (lf 11342766215)) (node (lf 121510062301325) (lf 8265042163909842763828) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788193594314358860) (lf 1071972722945146948) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 110510650499205) (lf 711647910458277904) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583339) (lf 1144006672784883740) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726246480931749908) (lf 9372026969911710318676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 1044909887320424456) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175854093) (lf 1080971123556745246) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841239) (lf 8855193846986918133790) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 140751649488910) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 738671706507608084) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10738647188) (lf 1080963973643788342) (lf 10738647188) (lf 10738647188)) (node (lf 112713432342661) (lf 9298059825442386935848) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1062972118746890278) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 130852622024760) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 17181573168) (lf 2483101701)) (node (lf 31338833174537) (lf 7600869285471334072336) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339945998) (lf 9298239976024551850036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 1071986467847127148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 107213658325020) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1008905279020367900) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 122604673695752) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 87970325856268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114909770817677) (lf 1134999476013858856) (lf 114909770817677) (lf 114909770817677)) (node (lf 12013887643) (lf 7600869293167915466782) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401457348696) (lf 1062972117538930708) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 1098959680723943444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 1135019269370642508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 918833291573428276) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 122607492284464) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 140753327358060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 140750239547448) (lf 13221666949)) (node (lf 128104447385737) (lf 8265096187314162008080) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573321) (lf 9298086854736732602422) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 738678308946083848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 1080973869248479260) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007699) (lf 1099000913752653832) (lf 1007699) (lf 1007699)) (node (lf 2089207) (lf 114358604988428) (lf 2089207) (lf 2089207))) (node (node (lf 46731190509587) (lf 138550009159804) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823216672799) (lf 8855355976573503766558) (lf 69823216672799) (lf 69823216672799)) (node (lf 942187) (lf 127558315409512) (lf 942187) (lf 942187)) (node (lf 17249067233) (lf 1098968479770247204) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100813457) (lf 1144037461594194016) (lf 15100813457) (lf 15100813457)) (node (lf 114912455598217) (lf 954873083708735560) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 134155384815664) (lf 15638257833) (lf 15638257833)) (node (lf 3326259) (lf 855774093315080228) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 140751448604740) (lf 13356032135)) (node (lf 1400971) (lf 927828389891653660) (lf 1400971) (lf 1400971)) (node (lf 8855446076609906966728) (lf 7822347340931912024140) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792662171752) (lf 747672308155727880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 810734797835231262) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 1135023662652096540) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 140746884276236) (lf 1728667) (lf 1728667)) (node (lf 17181868264) (lf 8560054940210190172174) (lf 17181868264) (lf 17181868264))) (node (node (lf 2080563207) (lf 1135006070465789987) (lf 2080563207) (lf 2080563207)) (node (lf 1597507) (lf 819749701456150568) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 1044957720103157796) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 10737877040) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 954842291477118992) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634004080183119200394) (lf 1135023665873649748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 127557509644344) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 1044926379994841126) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 130849266139184) (lf 1138823)) (node (lf 15503646887) (lf 810742500590780432) (lf 15503646887) (lf 15503646887)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 127557510496360) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490069641) (lf 819734300642795536) (lf 13490069641) (lf 13490069641)) (node (lf 16040386703) (lf 112161729380380) (lf 16040386703) (lf 16040386703)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852679219) (lf 140746615619592) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 1144003926154002462) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 819749700785061918) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353237) (lf 1004396185324437524) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 1153011674492731412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 1135007169977540662) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 8265069178910537269288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 140751649685542) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 1044939577892864062) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 140753326932016) (lf 4630618117)) (node (lf 26940786647049) (lf 9297969740255699828752) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 8265042165009354391606) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007367613317292) (lf 140753461993582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15944059559941) (lf 13087637532) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282405043) (lf 900819985864507420) (lf 12282405043) (lf 12282405043)) (node (lf 1826967) (lf 950363984107126792) (lf 1826967) (lf 1826967)) (node (lf 16980549813) (lf 1062937482385784844) (lf 16980549813) (lf 16980549813))) (node (node (lf 936836693155233932) (lf 98967590559796) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 137451705548954) (lf 9297969747952281223198) (lf 137451705548954) (lf 137451705548954)) (node (lf 141302345474257) (lf 122606553661476) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358953199) (lf 140751448211476) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88521357615247) (lf 1135020368882270286) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 1080962878159061044) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 122608297689136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 936839992964333604) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 129756331606072) (lf 1006706695)) (node (lf 127554691580040) (lf 8855446040869469945872) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573265) (lf 9298113876334496874550) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718443) (lf 87970057486344) (lf 17114718443) (lf 17114718443))) (node (node (lf 918813498284261508) (lf 131954482479132) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 954875276826345500) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007643) (lf 116009215295500) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 1153025967607234572) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 819754091852234787) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564831) (lf 9298086841542593069086) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 17181696160) (lf 1990885) (lf 1990885)) (node (lf 141304224686305) (lf 114360350670886) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 352291) (lf 1144046257687216240) (lf 352291) (lf 352291)) (node (lf 936859236700815496) (lf 1144024268058640456) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241449) (lf 122607492333618) (lf 15638241449) (lf 15638241449)) (node (lf 3178809) (lf 140748494667812) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 140753059315816) (lf 40134926016521)) (node (lf 130303739125901) (lf 1134993975837704220) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906933904) (lf 9298113888429124780108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792527921200) (lf 765686707202113544) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152566636692) (lf 1144037459110920220) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956932425629850) (lf 950349690858405902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833451) (lf 1062963870799069198) (lf 8523833451) (lf 8523833451))) (node (node (lf 1237127) (lf 1144013272338382900) (lf 1237127) (lf 1237127)) (node (lf 1663171) (lf 1080958479844114472) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140751649669156) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 127554087092272) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 1143993478645252112) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249052438445024641036) (lf 1144037462198173792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846282987) (lf 130856849883192) (lf 16846282987) (lf 16846282987)) (node (lf 3424585) (lf 93462246850602) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 140750239547440) (lf 1204363)) (node (lf 1384489) (lf 954857688666898448) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 8265069185507607035956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 134154580263028) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 1138699) (lf 1138699)) (node (lf 130853293572238) (lf 131952938975260) (lf 130853293572238) (lf 130853293572238)) (node (lf 974937) (lf 1004384089891045384) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 1153055654153191432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 878301994170105896) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 954857689606422558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 116008409301012) (lf 778319) (lf 778319)) (node (lf 1153060609606910172) (lf 1044916484390125588) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 9298113868637915480104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 122606955462698) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 127557308776552) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 140749434191922) (lf 9463472261)) (node (lf 57727112224777) (lf 8855256889685120040976) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 7822338321638029361206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 8559919828922833928200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797105876965343236) (lf 107214597963804) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308936883) (lf 1008906378532012060) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568218308758) (lf 122609506254856) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 139104664461525) (lf 936842190377009164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 112161730093132) (lf 3422740499) (lf 3422740499)) (node (lf 1024053) (lf 7600878300367170224158) (lf 1024053) (lf 1024053)) (node (lf 1153045214564942032) (lf 14966587440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099733975230) (lf 1153052356423565332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191075032088930599054) (lf 1080980471888609364) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101532535098123534344) (lf 918834391085056054) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282160193960349040712) (lf 14966980656) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 114360215535652) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 1071984262045827128) (lf 9597689991)) (node (lf 163834346430498) (lf 9372026932528314974224) (lf 163834346430498) (lf 163834346430498)) (node (lf 114912724066449) (lf 9371954895824997842998) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911055) (lf 1071944681372106760) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 1144026463994478620) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 122604942131212) (lf 1810635) (lf 1810635)) (node (lf 17249001717) (lf 140751448145932) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283283) (lf 918833285130780707) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 950357388916310052) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 140748629737510) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 711647907975233552) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1135019267827138636) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 116012436832306) (lf 15638012073) (lf 15638012073)) (node (lf 3375425) (lf 140751448342564) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 13086515228) (lf 140753864622196) (lf 9731907719)) (node (lf 1062944631225090188) (lf 819747494782369820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 9372081008709192351820) (lf 1728707) (lf 1728707)) (node (lf 141303419363561) (lf 114358336487432) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13892706443) (lf 927848736225869854) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 774711505487986718) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389402717) (lf 116008006647822) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 87970862727188) (lf 2072827) (lf 2072827))) (node (node (lf 10671546503) (lf 918841538581725238) (lf 10671546503) (lf 10671546503)) (node (lf 42336097181701) (lf 9297969753449839362088) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693605) (lf 116009617260582) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 17181179952) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 6715326490739862650896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082885) (lf 7379517383576880857140) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 17181696056) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 140748897321002) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p35636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ac410887b231213243798b790eaa14cc5ba514f88fa453a5b6cb6d14f51e8e3f387a296db05e45b691c9856e464e369918586a20c625b8c52b2309282e28884630a81246e53d9193123647645ba491d8a5606040cf83532391246e53d91db23261ba43698b6f14f614041038b7b0a42246c57f90a30f3221cc41085329237464c37486d316de1b3437785a723ca07248f38a0b14f6246c48e871b21522dc406c80b906d63b2a8f3c20716f60d2c1ab904ea3cb3e4c1b58f7ea3c70b8c7e651e1860e1f4e43187d2a3bf1b443668570a2ef21cc8bb51dd866646228edc34116f147661a08b7923af144c37f871ca3ab1f7c3f1887310561e6441481ad099614c28b1d16310e1474e2958357213d474629591cf86ae457a8d4d1a90f31473638187010ae1457624087010d3d081e8ae8206893711f424d51cb8a521c141ad8744a38f11f48e351c981ea071a8e3c5150931471623e8498a3870e3424a51c19f0a0dac7b851bf88fa12528dec82b1051081e8c986cf0dce29ec294834116f21c1438e871b0e7a14642f78679040d45763a3915ca37714a41b186510e8546e6289871ca2e317448b851b7894214c28c9d19314f546d62dc86eca3671aac35c91b18cae19742b851af8d5a1aec2b851ad8ca21cf2322c74d0d9e14a435486b30df219128d5c2b70661192e15b83348c8b1cf4322864b0ae1469e29091a6a35321cc41051778a4245da8d3c531104221cc8bbc79910e245da8d2c19d01da06fa8d1c14d05e146862ec86eca33f1bcc84b9189233b20848cdc87310e146660bc918ea32f1bfc8cac5190c3e1c7a8c9c34116f21adc5b6c33d16d946463698181231f0adc18c518d8a421b2c1a58728a317208484b51898a421b2c1a78728a30f09c42b8518586a6060484f51838a4a45a28c0c3a707b521ae436886aa2ff0f048bec80f0feb21b43fa481190c620428bdc50722f311ec260848d21ae425a8bbc1ad09521ca28bac3590e7d45ce3cc8873104214c28b8c6cf0a52171c2b887030c8a1cf28b7c179031d45b635486b30ae145ae41587a08f2b21b43ca51698a261d542a1516780e6046a8b2c79922c721cc3ef516182f21b6c18c515f82ea427a1f6c1a307da13da31bc5250c6d45765bc834114f5079e01e81e6a2b714541c68496a2b30fac85e45b58b6a16cc25f51578e0a1b6c39f485f83ba16d442f515584d215c2103c5870c61037617f85a3040d036606c800f01b9454e5d5832316d91ede36786ea8f5f17ac130454780ba074c3d782090a8e15340f2914904c11ebe0e987af0f62219443387a50f6e07942a48260a2a3019c25f47db909a1f6a130c0a504c1453e2878498a29b1b4c8a5c5df0dd5081e0e98223040d45263da87a48fdf207c3f75147a22a1e928a2c407083213da8a1c41509ed44ee333913a8e47199c3915141875600a21c4c371090e0e2212ec0a504b944fe2f5908ca27b074c2c182e303c944ee2f28606a273028408780bc84bb074c12e51378cca18b289ac5890bc1217e037821c8bf3013c2fc47658eca217a41ec861107944ce0d181a1005144c615f85708ee7219c3b9512f83ae0972896c1a106690bee0ea82fb056544ae2c9862ea253167c893c66b0b810e7e1b98417073d44961b88581090e0e2a209c413080613da3e4c8650f91448e2788420a2431f3443087b88e4717942cf86070aa2210c432882e8e371c6c2708722a23f1b8c25f511d86e60e7a88dc06f097d44662d285e0a22f1dcc43387c290971d94425511590ca1eba3d9c1db00a216640ff475d8eba1eba3b0c7610f65444e12f85e722231efc41bc5510eca20da12fc5e704bd443e746836b1cfd4436316910b8be217cc27b51098ae200a410d857100521b74883c18306391d763ae88390b814416051825ca2071ec443387b6a2031ed43b850ff86e601442cc839a8f970dcc028859907391ed643287b4884b219c3e5441f884a137c20f50fd90921dde40f8776a1f71dd43f5c8610fd543e60ed80510b3207f287bc8470f5321843d448338ec220cc2a846378a1e1502319c6330aaa18da87ac1d700ba0822879c11b035e43c63c190ef90e61e62876c4ab0f3a218c40c506ba0b60d9483550eb80b2168410450e98a4a11a42a050e78a4a439623e84bea1c7149422483e3087d42fe29390bea1c30f0c25f4dbb9b7636e425f50df8bee198a86ec33921b71c243838570a15742ac0e390d9833a00a22fcc373092616541cf45f78bf217dc27b50d790464356436880ea1a70cf460f47978a0e122c0d3881110c61e5a868c501034e14bc867c79510da208a866c3e107ed20261f584448e6314a425f873109ed1d9e3b38808a19705940c844a38952128c39450c98a4e0e9c1f18447087d431e13282a0a18b1bfc861c265066d4306292844f217f0e9c22150bd874e1494227843ea1771c143a050b98a4a116c288853ea16f1bfc39050b58a521b6c382874521670a4419b50b19cde39ec1188e80a15f1ca4199c7a1105621ea198c33309ea0cc2856c5e70c0d42ae0bd819b038d42a630a86250ae1429e15590a581720462851c52303324262850c6170c4e15c284fc19f0381427625c909b81360f6284cc3492129425e28e84c109f614c284ac1710359424e27e83f6a12302a4847c0ad09ed42360eb825ea1170514164508983a6079a843c04701ad) (ReplayFast.packedGroup 6 0x20a424c926f0da605e449b8bb3175a1bac23e85170f42058c24a81fb079a0f448708d6b197e08ec6f64499901e13048af833d105214040cc8b7b24e2479c24c926d17e1479e2918bab069246dc8f35271905219943a992670dd212643678bf096f7203c260820722be0cf441485010332148c1a691b716f6479c24c8bc317da2ef61918bbca3cf081c8a98bb7177b0a9c1b64b7b90521bfc3a991f7128e251491548298d6e1ad45d9480f8a02457c0cc8523040e2ef4369817924aa0cf440786eb0dd21d4c2988821105221cc415879910e221649378bbb069a06b45bd91e6a4df0adc8ed901b83b60bca5bdc5b90dfe2edc153863f17620d4418e901b0e42145c5bd8bb2a03717fc33b4b7b842e149c1a88939126e1bfc26e84e30a3212fc5bd8baf074e162c5d6837b2035203e0bc86d30a02148c0d486a10d6e1ad435486b3126e24e45d9917b08f614c40a6882322de064443681d1025604c404b808b101e2eb41ce848906f62ebc28c841f083a1c5485484eb09ca45ce37685a9097d2ef628081990a4645cc5de52678dfe2edc5dd85290d9e1cf492d86e6977b0664280833d24ce1bfc5d5849917862ef45e5926d8e8e49ae36786e8977b1404291893b127a48ac5e38531104a218c3fb882910562164411886d0ffa208443988710f320a9c0cc834d234e06b40d784d302d6129c25480df0e5a18e431f8bc10a4e49ac25c8443088a137c1f18721177e17fc1fd8677143216f42298bbca4d724ec49e922b178e1bac2dc85270cee17fc39084dd0a3212fc5df83a7177a49a61bd83b8a4571d4c91552678a461adc5d59173a2e6426292ac5290e8e455a91fc2f324aa0bd23b1c00b103e1d8a909c355247d192e15b83510c9606840d19212a4cb1b0c24c52638b0e15c2930c2211edd497e19e8bb6a4bb068c1f384f6a48b0d64922525b8cf21c6a92cca2701722f8250cca1901722efa84ac523069e425292bc47b029a123292ac04d03f9494e04b813b0272029c06d804b008e0f5c25d818ca2bf457c28992490eaa49449184815905620523f3c0b91d951e2e3f3878a900321cc40052518dfe1adc38e524f8b4a198a325c6ff0c95493615382a51445492e439884ea49314940e59168a48f1d5c90051cf8a4a072c8e752458a5249123d0c47d0f4114be280851d07c242943c1878710e6215c4008827085a127429751c388fa470a8adc47d22b549163a486510e81215642b8854a48712f437452418da2171c373515fa47a457a91fc2b722c148f637f8359239548e637f835b239548a63608720a39714a43a386cf0e7d457e9148bf7164e081c91c8175033e14ac280851d12a6255437f835722be071c19a83370392037c0578a27020214cc41687e70f16046c19e807323962eea91cc52b054a289c0e491cea45348a41038b2124722c5c474923123b71b4c15b86b705ea0bcc8ed86eaa4731484191834b0a0248e459182a706da1f8c41588290a6548ee23e86b50a2e470a91cc8ed11d21d4c19e8b150d6e48ae38d922b0dd11e8635a87a0a4630cf458a522986ae48c437f819f24520cda91bc7530d2148c61ab9231178a0d2c10383230a56457c0e48a21054a403a918c6ff033e0cdc19a81e10a56081c9188323064a24f48a9817522be1adc15e81c70392126406f80af14322f0c1529097105a1f9c3c58101005248d60b09167032148c637f819f066a0cdc2958521040e05d48af81c70392037c057810124620d2c80782a7054a288c3a9904ea4670cf450b52318a02078449e8a19054a14cc41687e70f16046c19e80731756472e15e91caa44f1f7c1b6449988fa145c24c40ed82ea14ac0e481bf0326063c0769226a45f05840c8922d80860bda858cfe7048e42c2915c61b0c22477a914c6d3243a0604144831ca32b1d4c8ca522782b6482a912c33d1775488e22890bea44311f424c521f86aa067c85a921ca15f1484857415f82ce057c014521d8a5606040cf81c6a437145c39052198172069a90bc3e309ed48562798422a42705e418a920b042a472e0c8816100510c5e28e84ff0de6472a18ac315097a0c5a857d0af0359455e1aa9156a42306b48b2d16506d9483e1aa918ea41b025c0c9520b811601fc014520988f60dec24447d190e61f42903c6572409205e43988170955481636a86d90ae1480e26b9188a4031494233853ea3ff0b447a447e58fce1f928fec879100f215c40351fb8c3e119421051f981720fea8fbc5170e3947d635082f4a3e703648f8c0b91d7929ee291834f14f547be05c8eb6a3971ca48ce8530a16742cc8e5413f860a0c2409f82b4a13f14ac1ad909ea3db1d2c28985428933059424c51eba1b62dea8eec48109ed2dee1a88335066e0b148c34b79a12200a25bbc6d30dd12dd6379918896e71444230853e95ff174457f857096df13b419b4b6d86f63e6a57fc6110dfa1c6253dc6f323ba425248dc4c50a5d081e53d891b15fe2db45b78b73040d1e8628b8498840f081c5bd8b6d16de246c53d85210f412dce1038b7b06961b2c0e5817516ea14041a08b790ea62ddc0cf852b0a4214cc410887310e21cb431f8b7306ae041c0e351e98c720a828dbc7df0fc621cc4158799105246dc0d651e789521cb28edc58d02c207f28ecc4e309ea1c8257fcb6d16de246c53d820716f614848e887a195fe428c3cc87a110e6)) (q (ReplayFast.packedGroup 6 0x14c2933c50306f6499c2454767885619bc3b38858a58705ec01452c18de61ca295fc6050ce54af62dc86eaa57716541cd52b987c610f295bc3e108594ad626a842ca56715e484452b182f6052a957d0ff05ed1d8e3b1881aa55b162c1cd52ab841a0c72883c213220d4aa605580daa54f1814337464f8c9e4a9637c873ca5470f842155293856e0c528eac04f073546de1068314a2f30f6425c86eaa2e318fc215513b8bbe0f72889c58b072d44161a391caa1d7002c3ba50d18da61baa85ac6a10e1d42ae0208045092d3d3603284be872b0e548df486d90da42ac7a682351f1542ae11c82431e9121b67bb8f45047a3dba433c50f0a7d219635085ff0e1d05f60be802890c71d348b848618a3e4a4a230c47d08c121760eb91128a3b14748ea48578a3a46da426c52b21551e5e23d8796908b1474868484189f645e241ac3512169079e2c281e6906315d489d426183aa0982417c23321d520ae0eb910484bf075c12f41af8a4606ba102c1d5040914d628e85348567076415942b583b20ad2158c1d9056108260ea820884170754105426383ae098a1c3c371070d0e2e1b8838a83cb074c0f241eb83a607aa216c51f0859123623d848c891311ec244448f88f6123a299c51d0a651ca629087288367148c0d941ab8a4606aa0d8c52303611cae290872a8e4f1484393472f8a421cba219c51f086510c628f84308857147c215442f8a3e10ba0f4c1d303d1078e0e981e28f1320ac3c447f990561fe2005c86100151e36430878c8edb21843b6481990ce206240fc86710b91fa643387e88f4f219c3d3481d90ce21123ffc8570ffd1e1e42b87868ebf218c3af44d990da13623fec86d0ff91f763ee88408fe31f743f84781903e1e023b7c81f0edd1e3e426878e8aa321942a8477b90ca1dea2a8c82f0aa1206e41a8550903320c42a844d9903a1362255c81b09551d7e40c84aa80171d7c005491b8a3a246a950c171035b148c0d6472d8a421cb284cc5232131282e2928a0aa3db14a48f65125807644923d7c1d70f5d42ee29490ba9013149c404420183b608020ffc1db03fd0e5e1b98396873b0dcc1ce469f89021a7a0a5c483029507f60ed81fc843b077410e45438a4a150a2a0c5250a8114fe292853e892f11f424b43ef86ee0fba1ccc37307314a7e054908687370dcc1cd443f8a4e10fa2a2c5250a890ec61ba83b08883149c220443d8a4e10f2221c5270885111629384448e8b14a43a2473d8a521cf23a0c5290e810b260f082c8a1170784845529d82f2064a0e2c52b038906fe29581be838314ac0e041c38a56070a39fc5290e7d1d0e2948742a43b0d4c90e51cb8df2472a8aec6d522b94a6e0b9818c95ff1ba437792410d9a2bfa94cc5d90dd54a5e0c0835d038f14ac0e352958c0a41ea949c1ab09aa10b2948c3a708a60f6a947c6051f5d4a361f18420a517184490252898a4e0e9c25f52878b720f028bac5290d9e45d2942c18f0326057490551a58a5646921e5c3cb097d4a0e1a9818106314a062438dcca4ff1494288845b0a8149f6292875908ce151293dc353231d2dce2928b728feb0e8c86683bb0fea1ff293cc58d0bc149de367874d24dd46663699198a4eb05e48e452738a5605d40cf80df06ae071a938c179032145c637486ed0d5a45c2937c52922eb1c148ba5267a2fa0ee284fc175213d14c628e8530a4b711ac04b818d09760f6a92cc3e324971444224841aa48f072c5b851f78d6a47da922d16306d948ce0a6818ea4571bf437d85708fef218c3fb52198ea6496c37751ad8c3646b2908c6b72455470e2899246a35b18442b851a78e921be48d348738a4a144c3ab854290e321cc29088710e51469e29491ac8f9b21843e651698ea61be429486cf2359457e36991578d6e1ba28a9d1a70942127c85750f38da61bb2761c6b70ddd2f6605c8eb28fcf17fc38f4671816a0fea245c47b0915125629585130396150a230c49523860e4431841fb83f6144c8af82070eaa49443f38461064a454c92a8bba88c3081c2929169039e118492685130eaa14fc37f8671068e0d248e58bcb0da605e418e8db10dda1ba410b84bf0d660f1c2f046718a4a1d54289925122d2073c230924d246614fc33890b9089e03645ec4671a49a144c3aa92510a4a066429186ff067a1c7c5dd8bad176e17fc36791570b7a1cf45d58639213219c43ccd24b0f3111862929169039e144c3aa853f24a2199422a846121e648cc761832524ce2eec49b89390c893b0e06c86ff17b20d1c8e592591d8543ce37f82a5248a289a3f3c1fb0a4a45a40e785130eaa14fc928915f040e0d34879924d2422486485c844f01b22f6419287e7175d486610381fb0eaa14948b4851324a2073c8af90f3249a406419291530da605e437686e91ba21acc25f85a90bc148469268a17064a4062879c34d0a2614943aa853f22d2073c92881990a46480422a846101b248449198bd9064a2eb45d8807701ca43ca5ecc1990a4648644398799214606bc0728bc117b20d4405c8ecca4331e0c19e8bb1175e03948525211854a48ca8f3c5232421476e31c90bea2cb213c33a50e98fee218c3c250e187460efa5bdc8010f05203e28592188933073c87441fba2be0664291820703f625244a5833d176a1adc8ed922b178a2fcc191909906920a9c8b241fb840e203c26084c5067a) (q (ReplayFast.packedGroup 6 0x51ce0958131083951c6a388fd31f7208bc7355471a8e2088c11d8e72a8e33a3c1128feea8df2154413546d8a2e146488e545f8026008406a4e6f8b22165438d4e659cde08e411682451cc939bea2f823f044e39baa2fd45f1ccd51ae00880d6a8d3164c0fe546783ba087400e90a09433286454954658f1620b2a31c0b902395186224853ea8bf08cc7d9545d803e05a2a2dc04702d151662878542a8af013c0145455885e131c298410389fa14c207ec10301fa00a2a29c04b289d51460888eeca89f029c06b544d85120952a25c04d00a2125aa24d3bf0a61511e3da908ca3c7478c41154458b961934349544389fe14c2a20c79f100e1e7429180e507461d7c266842ca64b1e6c05c850b264950fe269842aa87b428438f543b89c2138c19b543984ca09f29d8c34f27624e3aa1bc2110b6d50d61f580289daf02e476b543381723b1a86cc0470096125a0e1c20f053505fea0f81c5038605fc86c4743a40a1d0a9f6c0ef01e600a2903c04927d91d068e6873f8e7e481c3a05431a05e044c76f542f8b861f743d6542da76606b2a15c4f1083550a60cf81c2a84f138c862542589760f62a11d3b325415006a1182d32801508e78082e11e8d50863658316a83f066c0bd81c08d4b1a94420541d8d960c1a958c19b2561506e1328280a8330b5418354178a3218ac38f483f8ede20faa0ac43908e9504e01f80d6a8230f84217540f8c421c7aa06c2650661502e31f872ca813068416454078d3a0b22961c17f258545c61f083a322e13c9e1688f26a80b11a42a254038c421c6a9e2d3c503654e1e281837b270d50061688efca7ff1c0c3a253fd8f521dd2100c04d0b2e08029fdc62104f94fe6027911ca7ef1324298519d8e5a467429853f5878e12fa9f9c5a90b4e12fa9f8c663053d4f2e9e5843ea7cf13ec24653cb853210f28f1c7fd07f541262c493ca9fc33f8416a91e29fc341247f053e5a7ca4f9a9f7c6cb10e321c429853e585aa4f929f6c59304f208029f3d3e71f054fae1bd848aa7d3029489753e785a23d3a9f2c2e31e8d4f8e26584c9215d41261689048a7c3099413d53df84ca0ce29eec3b71f39478636591e110ed3a867508e4302263b8a9edd3bd07a921c64388820a7b3146430f841aa7af02e442253d58bb20f529e9c46502694f4616282b70d894f3e02480d4a79b02bc01453cb8b0e1c6a9e4c5870ddd44ae2fa912aa78f11543298692a78b4c1c21853c389be14fa9e0d097277f4bcc41053bd808a44729ddc37709ed4ee61378028a177194485d53b780ee046a9dac6a124114ece8d49096a7630ccc39653af8bae1bba9d6c5b90ce94eae10a80288fab1f543e9916b240721dc90153a98c7216da9d3c20f04a14e962f78570a74719845f3481b90361fbc1c3532981ca4ca421753a184e20cda9cfc0e5022d4e7607281aaa737181454b5399846e40629cbc1eb272b1fc43d653938b220e6a9c1c73d0e7e18e41a3938308614e46014819d01fa06fa9c7c19921294e360cc81aca7170ec425f538981ca20629c3c489258e0ff29c2c503219a4b1c244538390161e8c0d747e782e22dd4365875f10ed136626c83fb0de21f9a996d32d03554e061d7810521c54dfe852866907f54df62899250a6f716541cb526b8e9e49aa867d0cf0a614de60bb809ca6ef039477453758a2e1ad457f5373814e03529b8c7050e894dbe1d3843ca6db48ac38c52ffa5fe208a9b5c4d307f54da68de8532a51702140bb81908c37186c94553678d9a1a7a9b2c61f08ca1a529b1c04b07314d8625e818ea6bf13cc210535d8bb63b0a9adc3a325454d662ed86eca6af13ec260837b25894d562ed86eea6a70e742c8842095ff1d4c57f5351838e4d3e07d810100514d3622583e3259921861d18860a6974c4439048638d9e218a9a4d1a90a614d1e04a8194a68b1d1c37c93438d9e1cf29a0c09503254cfe162869e9db302e476c533d820e071a99dc4bb03214ce636592c0a66f175c2b853358b324472999c4bd03254cc64038826a65f05d40c9532d894e10b2995c63f086210bc253932989aa06aa96ed2dd03214c9e32e865722d94c963ca81a6a6471d4c2ed86b50ddd4bfe05c92fea64313c4390531f86f20fda98ec80710f21cb28bfc37b0a0645fc245531b80960e6a98cc65308794c5e8558258a5bb12ec25e83d925ba1baa98ac6b5237d4c4e0a68496a62313c4211530f8d720e448df530d8bbe175c1cd530b88161c6a430c0e510c14c26382873ea60f201c3cf52578d42495a982c5b907b14c0e0bd84bea603106c025839ca45b010491652ff8a161e543fe81a709aa0fda97ec35d25554bee8548720a5f3134c39352f789ae1ca297ac26f066d4bce877919b2407480c84a52f18e961be436d835f0e7d4bbe2f285750b86182440ec81d10754bb60cf81c6a4f71b4c0c0927aa5d70f048bed17d09114ba61d090e28c03180438752e7869e4b5c8c4443b8bfe19ca1f7c5f708760fba972c3a7087d4b8e920922b0e394b7635092dca5c30f9c20e4819874610b22e0c5c1103220ea96fc04507314b761bc8488a5b70f9427b52d98eb21512969c51325a505f60c1817ca5af21ec8b581b0a5ab1d6429f52d38eaa14fa968c0f908814b3e07c8138a59b194c22050d7a1ae1222965c82121de06aa964c0990bbe4a42963c7ff10254b1624590d51046) (ReplayFast.packedGroup 6 0x1a3c0988190998f0bac3754cc38b0e1baa0f3c3b308dd000e0f38003016a4f8265cd1471c1932ae6db836b1bcd327e1b383651b65326e1088252942b4ff405e491f9bfe0dac6e947dd8a52149438a875a8edf13a427393de83cf07b40fb81db000602d427484e704ca52b419c82e9057a526427484e50a4a12dc29581d10ae606440858125012e02cc01481e7123e24a445788e51242140426294488ae7149425b852b03a201fc0c8454b9a7e0d9c6a44547803a15c217fcdcb06d637da10dc5710052086c18d425d824a482c13380b283cf14a425b8a15126a482c0c841e580b252e20e9c0a504c5000e66c8ce70596346c00181e5005e078c3d287a7222a1ed43e181d303ce0a1467594bb0ede33a20f3cce719b2346c00181e5059600bc0f187a5222a1ed43d387c303a609dc05581e6840b139c294852509b608120f3c4e70a52149426d81e7055a19942a58e39040b52ac3ad41e78a4e14ac085811103ce04241488289051a01546c98e05040a0bfc6fb41e786d634020e9c1d304fa09ec2a3825d0ae652ec3ee81e70222341c4178cf883cf17bca5d85270a52149415686650cc616740f3882f1b0e104469d812f08e91f7664d82ad0cca1f7409081231a99326e08582990fba19f41b38e028fbb14ac29380a7021201542f785290a4a198c2ce82091b0e1044a0a45739b260164104854d2119097612e829705260d9c702425d8ae6097468645738a4e14a42f785b10cc6199433e82ad022234122a3cda92976369c4178d79052a0d9c6d041e58006346c66c8ce70596099413e827b0fba36a466585730f8a34342a38d93007e326c715857903ca327c3d24c9b80c6093404e83d31c391f16293852b0f891f76293852b2976326c6d38cc30fba1f1468347dda976151c3ee8d8a993f1ed412e4c9b8af207943d287b5193e32ac65c825d193532e61b382991971327e293852b0fba331c64f87c5814e1f12663c5270a4a104433e812d08e9327e6d28d050a8e361a3eec5ef0a4e14a42d886630cfa00123b7c76f0516336a3b7c5a1041201741488cd28ae704ac6a9454b8cca149c29485fb0516198c148859d0b4a079c3368d0b297a363a0f3cd8b297a341a001c265000500161b58dec80070b2c66c8d1b1a5e079c673827d00061e943d587b50ede00142b9803d0a961f746638411193d331e89f8da4997f17ac1314c9f8a4e14942378cbf0cca042c15647dd80e6149c259852507660f5c1ec84110d0e11d4085812f024601f402b8cf48a97079c3ee83b30f5a152a3eeccc70fba10440688c9e998f0ab40858c9f197f149c292841108e1327e293852b1b4a32fc2f587af04c6341404f949c8fbb149c292852b0cca11bc6d28cbf0bd61ebc1318d05013e1f1608f949c8a9744fc6558da707a63692002c0030596012c20b859107360ecc00287ad0a95000e16581e3000607922a5c5910096105c1cd87c50bd61e943da854a800b0b2c1d987ad0f8a17ac01780052292078a3d6c5790cd6167ca1781e4800b0ecc165802f03c61eac3d6876f0fba00142bc85c38cd6167c2e14005800a1f166d383cd1b4900161d9804b04c6027c002807d0f83042c06b4573a27e368a2a5c04b082e0e6c8468cab07a2369a001c5830af216142a585490ae60b2c0158001000600bc01c8d1704c61ee43e687c11a4a384c17682b51bb91f0620b839b0f8217e4716947b199d1f0664f83d11a55079e0e987c50f821ea43da81e703c60794000802f007215cc2a485790b0615fc663827704c6345e6d18d171b56105c24993f8998f331c7134d2fa952346e6978cd919ce0b2c66f8db71b8e09f46cd8d1b0f4a44543da8e331b960a5414c8d7b0a8e33ea719c5eb0f5e098c67d8005052652e46bd4dc79a5e36dc66f8cd9059609dc6e3857f03ca1e9488a828d050e0a3c67d8d7b1b96383602e94b89b77018c0144d2f89d2139c1a390c29a37074c25984b5096e079c0f1913d1b7600e46e784170bf2346a663ccc71a5e38cc7068493291552f602e8208a88f511c3d254bb8b4a149c29485ef0cf2198aa5cc5a3041152de332948ca96b18642b84cd999ce3364292852b1a6e07440978d6aa96701742d0820899cf099467354a986d6338aa50c1990a02069a673d49929525284292852b03a204c467354ad89d2139ca5654afa95e1bb2a58c5d908e152be37485c7235d52b615b8338a9571adc39054a9a932528409594a4a94f1b2c2608316a94b149429581d0a9471ed489754a189d2139c25b8191293f0ba419c549d80be0422a4dc6e50e421d6aa4ccd3f06d635126f8c03503c50c161828df11b6608e46b1549782e20d3c6b7c7d506150c161828dc3047a3572182c235048635ba181c30509520c0a87bc239047e39ea844c57f211243dc3045089806a4222a4ac3cf21fd3c96a4a8f2505c23f12a4ac2d305a23c3aa49c1cf14155246083921ca91f1a6c164544f807e047ca27430f828e0c3c164548d8bde18b298ac5172629522e1e8858b008a0e729c3c4c3270d522626285348e4715d43915487893a129c29891a90359521631f94830e4e127c2528531266210aaa41c87910f6201c8de842b093a14c2a40c63f22e21b2c98e547f8bae1baaa3ec6eb032251ee022858b07a20e6aa3cd057202219b482a54778bea164c13a8630a8eb3eb47bd866d1f51036e139804901b5)))) (q (q (ReplayFast.packedGroup 6 0xbc2a6cc2a70556284a8c0c44f2301412e7c2853d209549369268206a9af0f8407281ab29ab4c1c21654cfa99e40daa69d4cd1edd53461538206a99f3de429e9028a6d713249b554cda02214f480c529386a24a4a9f8cdc51c4a19ac71745638ac6077c2b493f0a99707b412854c986ea11fc25f54c7818e0334014529b82ba4a6a764c2bd29893aa676484871d5153160b9814aa98712c40c74d0b9a160872a60c17700e1481e342920704b152fe0f081dd063552ee1ed83d72973162c88e54ad80be00fc04e54ab919a233c01454a9917e22f4014517da2fa0ee2301c60306fa0fd2a4ec65326dd4d060bc9340a5570d7c36d81792555202607f8808a93323dc47c8028a92f244c48a8028a90b026c0ca542986ae50a2a38c0f925cb114c9725469889e15028f4c0df23d151860c0835d038950fe31f8672a86b115c2a053eb8a064faaa17c56303ba077c2b4866305391eb611c87aca82b1404a2452e782e24b9a8bfc4c322fd499e26192669a17077468550f7847a43da9aec75326b9451e29491469ac716546b153fd8de646329efc51128c1036e05580daa58b130427d92c484030bbc10053d9857e45729eac63f287e1caa9d5c6f3069a454a9d3c44308820ebca1a53379236492e41388550ced0fbe1d1842a816313dc05883eea41f1b6c907523f833e14ac37f851909ed47060cf81bea34b07240ba8193234a482a8a4c3e11031451e23f837522431b3c25f509ba3820d941b38f6ea0eb1adc38d50738c0a21d4435870e9ccb0dcc1bb924a9c73143c8df4e3386ee0dd422b80f9087d38b64a189550c7e25326d7c45f1b5d38ae0c384be9c4f41cc813866920e9387627a871e9c273994a384e0d86e60dd41ec4e058e5237fe25481ac9bf711946e54df78dfe1c7a6f6c37306ea177484d4ddd8a5211fc1ba8da38db6368a6ebc44b1b95373e1b9931512c9372e1b9837727b1371e27e83e123c6425a6d9c7ff104d36be1b98375012e0f5a6d5c37306ee146430f84229b530dcc1ba93d49b4f11fc1ba8da58da6368e0bc84be9b4307b412c4d9f8d6e49b26cdc9b1134e0dec4e24d9383da0bca078c0f107d610fa6c7c74d2685361e28784969b0302e458d4d7b841a0d4418e4d6389260e726aec5cf266d345e15780049a1b026c2ef82589a0314cc8d481ae99f713548a94cf98b1e0bda675c6e505ed0e7e0258591073d338e04093a699bf193432485709997083418d4cab80e60472654c2e90669000e0019498993f07840ef8338800b1b2ca4b4003800652940978004923f17f42b8482f83aa20ba002c0051b7d1f760249468884b1304a24420582560742001d499193e08143ee8d17195232ac27484e700060ba421240039a2e000c6528207052609423eecd0106d633ea212c28d06710816102891e861b1db43dc43058a52149417fc5db0eb50bee2c68d92840b52646c580df00060b2c102830503b6164c1868425199634343428d9305fe1f746548dcf05d236bc91f8697043e092c6bd82fb1c19332e2c994a50006332c021809503f9332e25a8ca905de1baa212c36b06190bee3d8842505f532a625b8190861b037c6c582050b26332ca52800319be338c686868505fe364c6d98ccb0142042c06f8003059604d465a805719d607f4103800d009a32a4186857299d7149c292821f0496177c6c0846f29720fc43d88773017d338e06f84b519c604d434487dd0dd5338e0988dec99bf5294001802b005a07f404a8cb4860b037ca4c8d8b040a332ca52800319be0c146b180350596343434282ff0fba0bcc6fd858303d61e943da87af0652367a66fc0df1b16081466594a501be000c1b58cdf19c60c161828d8699c70b2c68686850fba373c1438cf899bf357400182cb19d635ec1038df104a61e9468691151c1a0bfa102c2051b1d332e671836b19bd081610294a50006332c345858d026a364e1278d9a99970814a5284b71b420bac1778d931995368625a86ea9b37010c0fe4d8f840a52940018d8f0262366c15b83291b420a543478ce9849a33a26d0cceb053e081c33f82529b37529400182051b1e062c1784d9389ce13a414783389b1f04d4652868b04b2081a6c5cc9f1955361e103809504b135e60d284871535151e13482671a16151c10e4d5b853616c43314d5384ce00a269dc5b1043934be17786e89a570f8437994849a4b032c0144ca59a4a32946ae823b195d32961208235194934966d98d63046e32d2690c3d3013932a66548229045632d2654cd81048232a268dc0350142285650a81ea9a2f0494a524d0da97619fc102430d85f20c341498287052a0bfc6908d011b3e375c09e87af22420ac266cccd91a7d342e2b08219005115ce2d5821c84bb018c02f829e8007139c274826506720af40f094ad0006087c29385290a4a12dc2958d0b05d2063c0c881d10ae6049412e812b0ac2159c140821d053e198c33d891e9a17139c274826506720afc0f094ad0006087c25a85290a4a12dc182827d19d6161c2d59467043a007403185710322184c176875b0dd1341e014826704f5341613393aa84bb13a4272812b04b933e66ae8d9b19f6372c01a85830f5e45240f54ceb99d636cc6ae82231af533ae6758d5b046a3602675c2290442358a674c5ab19cf018c10e4cdb8bce098a66ccd3b04523512669c5e50c11333e020809c9997) (ReplayFast.packedGroup 6 0x3a163868e84ac9f0bacb26c69b0d89592e1a6863f1bfd10ee08c80b5087558360b8960cac930d241a68c58a60f0394b1d85350996131c24e81af260e53f2b23c4a12b2559162658532ab270394ac9842eac871b3cb1a56418d9e58ae3309634a6530394b1d8533068e20843a290ef100218e499453d1a5e658aa8c2d3d1230958fe2e886eaa7c714d429984a1093e4f8a8bbc34d22ed58f60d781b109ae128ab1dc5332c0e2082b1cc3511af60c7410a809cac6f197c222563586b24dc26ffd0ef23361cac39684d71bfd4fde1a687df0fc614748cd91bd27ee128ab19c5ff266f16f499b56318502541c13d562f875a2022b16c0770b7a3a72b15c8210a6546a68d48532ac53357412c56278422095ab12c5cd0dd9588e2c786c4ac430b0c18c561f8da21baab0ec2dd0e1d0ff616283fc9de71bfc8ca4ea39d46044c779561b8906120416456198cc257e2b0bc32306d915462a886a6ac2b1cb425293d4ac271bcc395561184de02cab07c3e329dd583636590aeac17175437556098ba21bbab03c80121de039495ac1b1035e129c95a431f8db60d7c18f9574abff039c321876281e3114c0785229809648a22e9c5d32bfd58162298134ac071f1c1565601890e424aaffc5c90ae157f61f380b2a77711fc9dd5521aa422082a8fc6892a3d57ee16194c4a9b70784a6d55f981f21134afbc3e3088157d63158720abe7107c2108493264157c63c787ecabdf13ec244557387c655cc22255ed99560642af5c2ab178d530610794c0abd30a9410355e788ba1a3a90bc527242d4cb6072880121de135c269932cabcb0eb42db55e38e1a41eaa72c0ff29c95786072932888770f8c22395dd084218e421d5329a652129c21855df855201dc74055dd87c6111c9b755db86b21cfa8eec57121b64772aecc4cb0a61575e1f080e5265951563cf90ef100e2084a2a51fb8a3247eaaeac62b0501433e28090cf2941574e10a94c096f312c40bb8b78aba30eb425f531d8c7e4c749514333866606caae7c2af06154bd689992f4ab9b05cc0ad818ca3b7114c8ed5229a23a48a4ae5c591223957267a882211ebd571e0a295c5809a05a2ae1c33d18615706378871c9ac7013c6b155bf8fc646f4a4455bd957a0dec55c55bb87465224adcc82110024a8a863c351218d56de1a8909aab6b0a9c42d55b3867a30b2764c15b1d9156c619e8c28ab5f0cf460655ad86920d3456255ab84ca0a6aad4c171069206c2029c16300a5569e1618168863f07840ee831eab4b51bc33a5577856e55daad1c6af267d56860fb827aab3f08ac0f2521b83c2077c19846c38d86486aacec073029a0652acdc62305095636ac6920cab330a84acbc069043956562c8858f237d564e40587a3035556460f69438ab1f531c13d531f87c24c7aac6c4bb2975562e9f68132a2a301ac8a8558980be00a2ac3caef15a20dec56e4ec983423b229a9d3530839561604891e782c2065242dc34902e2479a2a8c55110b5560ea688bf8a5eb4bd401450f1a1e206baab2c7052ac956061ef83eeaaff15e40f5557d95da0a9c543557b86b25032abcc58503d555de1a8940ca1b3436406b553787ea54dc3874053872642ac86c944b00a555d68d8953caae712b427b557187fe13daab7c359066209945dc556d88921502ab5c193031e0c7410a8cceaad30d04553556787ca09c42fe55658ca254f221ac435097d558e7bf8e63046e3d42ab0c26504fd557e1a88f98aabb0994a1d555b87465352aaccecb1d0e043477a42a386a2083415154d581ca0f84a6a555787be1112aaad0ab0321554e36d835526e155462c88396aa9f0e9c22994ba8d83026c0c846b18d821ac42b8554da04a3dcc29e9020aa97113c29f467184fa09ec2ff8670aa8743fcaa1839aa9ab53540d855498c724dc28b3c0df22cd4e261f09388aa8f181451250bb8ea20d6485d554583f209f28a0c3752281503e3ab940eaa87164413e5541841a4a4a9edc44f074e4f6c8c0476b8ee61daaa9fd4d9174d54f636d835f0e8954ee1068250aa7318e486050f1a1e20462a9bc3790d4238e2a9ac4570c6d54ce1a6834918bd469e115836c8c371be43a4861b234d54c636086b1236154be35f86270e4142fe22990beaa5b0ebc038552b809253caa94c2e11fa9549e2758444aa4b16d410e55038aa6540a2b1c1dd0ac5384670883f31c61548e0bc831caa43466c396533580a24cd2a8fc67d0e7954767378396aa3701340ff55198faa0d3c183551783e60bdaa8ac09904ad544e0a6951183da0bdaa87c6dd0dae4282a86c55b0ad218c295dd14f2576361a884c1db03be09ea1fec1e1058644221fcc3f9098e0ff2a85c0f3041e0a7aa84c1ed04f540fe169903ea00f0b4c80352ad879a4ab2a83c59303fd54162fa862caa07157431654519cc651447bf5501875602241ec54ff841e0952a7ec0e5085953ee13c8632a0c3085418e505da02a41743359060a9f3083414d54f787560f6aa7ac26b066d53ce2cb81fea4071e7490154f1860e1a8415782f4a9df0ebc22254ed8df21c7aa75c527074e4392a74c3a329ad539e132829ca9cb041401454e385c23f7aa4ec6130ae134161518d050541186e30d871e88a31144a4e54e1931a264401440f1874e03c2a6fc37b20dd435e1bd90d70a6153762208445074e11e29ffc58f291a4ffc31654db83b6)) (q (ReplayFast.packedGroup 6 0x5b8e35e9220adc318aca0d56dfa7e61782b6ec2650eb959d6b3a8532aa6302d456080b9178e310c3158519083e1c841bc86a1295930263678ac106823184b6e8ac1067a54c460456dd8df20d643a25327a64e4d12a98c65d131a2644a9893d923622f1c85081f928715b6e19e8c08adb302540c8411581be045267dd09710461ff427d83fb26d633eab6bc0f528515b56aee8299219159ae0b9818e871f13cc271845f071e033c20e534b8a3218ac9a547e98b2e1fa4198943b05d61a6c3d9966aa1eb165c3f4431583c2077418a4f2f8aee3cba3aec19f0e0a0d6c19b4261a22a1ed487a854d04c108263ae820896f70f845bd842cada718843a98df6ada3161c316524b8556492c29956cf86c6041c3a284f109ea111425d81c685ff1ba417f86eaad9b1b4c87986e90b125932b65c09b03255b260b9815b031d5b1e9a7828d283d5b16b61834b06da1f7c3f1919b237a4ff4b62833d162a1adcb638b1f212e475c59056c786960db43ef919b27fa5b14b61833d24ca2c528ebc75523ad5b165928aa12d87066442d56c183c2077c19d56bf96560dec59856bd87ea199c1dc556b82f255aab5dc03f03195ade757810d1ca93d3687d80c29b4714a46d14a1582ee3d322bfc57f14295a9e1e48065076155b60ee81df053d2de60b98b78aa5306740df5397807a4e5c1c34f0f9e1e0b94a944fc585c63f12a7ac2d51f954fde0438093005244cca7a52eb86f64baa9e2c3a301ca4f129b3c1c9213d4cf628c862b216d29562b890db0d5a0afc9b34a5382ea072c8e046458a261912528c63f0de64afc4278a4f9002466c95184a50e4d292e0bc8318948b1444ab64a3b8a0246a49c74a31a2de4a740208168943f154c2d58a018d8a1baa4f7c6cd21151c665188a5114a64fdc4f796bd149e1c6429884c5148a1d4c2ec8ec32d4d1c66b5b871914aa28ec4f7882121de466c979918d14021bc41ab8a1e94635adc51d871914aa0d2c3658a311042466c979872d140218fc0ba819f06ae4cf45254a31a7ee5af42998a4e8e331c645294a1f867a28c4b5d8a1ead63067cb5850758c421d4c83a56b793de0cf4b5b56bda7ee293c28089eead770994abb8a3b066e428c0cf8a00a167067c38286cf21651c666cf8718ad7307b46ae8252ad6f28c4abb8a1ea7ef4fdc52956b58d9e1d3c93746458c8a4b4a0d9c523100a202c3af87a303655ace96d8570ad630d5c862551f889257da8c7c6d3231d4fde3aa851324a21c669fb8a308c8b1be4367951f0c8a1c629a1c65726854fde19e89ee94a74fdc52956afacde20829fbc34113dd4bde3ef93f710ae466c24f92f6ad5b19dc42c91bd0a695aae38e86ef0dd2169c91556a982ee021c0c956a7867a28c2b52c4b103215a8e06580d30051206e1b8881a923f11fc24084eb09da247ab50c58b0739074e2f381d2ad3f0f341cb4d498f6a097a6a3cd491a8e12fab4ec55d0bc15a6e0518cdaad3316ac65c56978c46107a65cc85f043a01b425f41e9997207a2b42cf7f1dda043c75e4cd38cd2334a0abd68502ad0b9e2c182e7007207a23c0c0a50f5e03ac3c087bcad2b003c13381fcad2705c40d8569188d214fab47c1cf0a855a368a08029010e0f5ab45c34f29014f9e0a693e6ad13194c3485687833606faaebc80121de0664aeb543588ae50d2029c0970a2a0e348ad845f00a60f5c0ae914101924b829bcc18f26f20652a8cc6cb2a315a16af8838a82ab04f40aa4fcd844a08dc7f44f17ad0a3c5c1698fccad0b0b841688f2aad070bb4845568187d21112842c66b0cda4212b3fc63f2cdd59f627d84fd0a022b5a965c199259614cab3dc199284559e60ed81dd04a1528628094a10f2a208c29956778f6607fc2c683d89a03066468051e387c218148f18532aceb519408c56738086546e2c681fea07b120c23e8168905f40bc33590768fd30bbca8d47b18aee20bc1c387e90f613f560cf870521653f2e7ea8fcb05b240f27eac2cd05a23f52b38c6d31af559be400919b085d582636886cd0ae245b4b04566da05e416c11a8fdeacd7125c36256698066069405e56679f7a3f4c1168fb4ac8f069454b538b8b6a4e2ab22c6f90a261d2c38e43098d960c22aecccdf0d1953f625394fc8877432406f82ab0875564e27e8532a14b213c42c8801237a14cc29a84c7093a10aa5bdcb7b2149460623e84810d8910c62ef809b230110be218842f094a4be2a1ac0f7286a073426f84e3087e12ec0df41b389a206ca8fed5e110425914b234433836206bc25384a909aa135c21991fd0e5d5156b039455104257629bfc3e101ca142c05c81990356564c3cd879f0ffa1e1c9bf473d8e0a1cf2797c3b7070d3c3e79782e31e1d469623692d881db03b40cd91a4a3df03648f74eeb8c7e3baab1ec34d2c79599637c87470cc24d0ab31c1052c1d59860bc86d3297d597e14b8299063959760498476a5bb06240c292dcac7b466c877963cacb71d4c8d055d9836206bc25095d8abc3200487795e0a76f0a949db54558f3e5154b2cc807093a10c2b23c5330a6a131cb23565789fe14cab2ac34d260f581c4109306abf7357437643958d720e52a1ac1cd28694f9e26093e6abdf0684afd54ad898257ba99fc6d7267d4fae26193ea823f047ca56454783ba151a9d5c4ff27551f9e29087e6a5d7130c97556538b9a1b9ab28c3e50bf9) (q (ReplayFast.packedGroup 6 0x28765918b1705565b1250dd27f12a6289c5f4844f143603641a08bf92de22f7a50dca1b13f6288c50e8175037e070431f80df068e5044403887923061cac3798a2497d349fc4a980d90a82144c1a08be1944a2f645ef4a27a3860d048e88b2490e75bd44398a2712a74744b7c4873adea289c93f8be10a2621cc8f68541154625544a98b2703f641fc9124be1adea289c9de96fb0682427c5924a27a4fe289c54b8be123da0d045ef4a27a4fe2fa4289927d0c6647bc51394050e9e4ef6551834117f9289e5138a232a8e4dfe3a78faea3df2fa4289927d24fe042c06c91ef251f113c7598f7501720aac54f51ef8c664dfc9478a9923de2f9a9bfd3bd153d4a3e33284a70c662a8c550874f251d2fa62a1946909321504233874f1546289c5f48bfb094f0394155937f094e2deab7ec34d085d5bee8e88a64adf312642898b252def0d0453244338ff60fea217c63f085e039421956f5952a460c1a08bd4ade7041ca1456f1855602e475756ef8c7e1b2c39640b181624dc2b76c6d325115bae93f8bdf280a03648f88a24add3493475753bd86822fe28f7c60523dd4bf60c086d325f9468690084670bb2468428786ef09724ef2b6dd3ab25be0652b57c1dd03b6094a9dec3d507b616549de538ba2364e2a8bec4c306f60e8c8be51ef821647bab50c0cf2d415a0e03b85b925d558ee9ac85db2c121844324868cac2f1a6cb4155ff89c217f2af8c6d10b8e1bb27f6d5f120223fb41108fd0abe357c47df82291f6d57c611182351fc9461e8c382a0a3ff47fc7c055eb814e421aa2bc097241a5aa40ca817328ad578e1bd8a969e5f00c479755bf9fde08e47f15487846e3d029d5c04f07314e7e0e791a4a5c74c5435a85171cde4b8a975c50325d54e460e7854497af289c5eb8be12ab62fa29b6cbb90ed30cf4550420b8ed201e202ec05d04154be69b086ec871300ec1c445a1a24a00ec24392288413168410452b589721b9a914d5f102b1471e1529616a26b4d3c426507f82ea5614b658193031e11cc042815b272107360e68b709af705e46bd4f6582ca453a756c34d1bfd10be3d1887d0f3e201c072863f085d38a622793c326dd33ee401879b2569318e1a68dff244d31860e8817525d9316e96184be98ab1b4c87991350dd13136367926d0df24d143a386a90dda1c7c2f78d5c98875abc84b4c39ab7e0db2604cb871b892f1e334866d1c512e1e3868dcc87df4be41f74b458a3218ac6fb4ac1839a5b5a51fc74f0d9e4c224c8d5e320fd263e0f693e0931b02e4aeb8783273d262e35e91c68f2f037cb1d477f802e035a2ddc51108921072005cac100165b6a1ddc199275502ee289853f0d6a4c543d081630dd21bbc36892ad0b16102c9b6405b839e460a005c05b18b602ec560834118c2144c005853d24a1002e00583bb147e57ac1528b872b222b0405d826503da09ec208834118c21bfc02d8c5b0a26000cac280d721220dac6a143bb9582016c62d81cf0775002e02d8c5b0016073c56083bb8682460c630400b80b6316c05d8c0918c62b044c7898b147e0eec5a2834d03320d04630926518aa16ec07180e101ca3134224844f188630e405c84c306f61e5c0a8814f00161ee462a8c4318720dec37f8513178e4fa4132877f0a7a5474801477f9d5a48a47b245bb958206640d7879f0f0e046405c8bc72a62310a1ddc05b239e316a02dcc0918c602ec56085010a66208402d80df2c7a2d1407a852d020e040407d84771812318c56085010a66208402d80df2c7a2d140ba8ec929c20e060b080930321016e5608c0918c633ec51f91c1168a0d340cc805b2756318202dd26518aa33ec51f8c0918c62b0428080bb0a66208c86a882121de263c4c58ec923822d140cc94872c7a45dc0d68dff00b61bdc37a816b02da0e0409883bb077f05340c843bb898214048bd90cf091600dc05085812bfe002c3bf80ea870330246318ac103321404299882122ee1bd437b84c1104a1fdc4c6898f1322262c0c9920d031e01cc04a920b187205345c3809f07760efc8bd8581070216ec3b151c182ea07248e04cfb99f62d14b5dc1752c770d5c97655318d6e4cf267dc10b1812318c56085010a66208c86a8795104243bc29681a9069a06640d681d1275605ac2508c6124ca31549198ac11812318c0cc93ab18c214048bd90cf101e122c35080b518860de49a58bc6817730246318ac1131a2644b748c5b0a0202ec51f8cfb168a07441a681992c76454c9d58c4d0de23184764926518aa425c410882321de58f46ff90d5035a037c31c953102d64e9c75981612d7533ee1ab96e918b62b042808533105a1e2c0ba80bb147e26344c88ec925da037c9a78161032201cc048811b054a2e1a05dc98d132202ec0768b4481772b04b748c5b1812318c0cc93ab18c202ec35b933d178d02ee62180bb043340bc1b5905a81772b040cc96e918b6302463193ab18c2499462a909710462f1c1a6882121de4e340b7816d02d637fc31c963d01be1ff4764850122a61bd437b86f109a626344c7899113161adc10c90b70bfe33ec05d9131274e3134aff838307e933ee6048c63069a2b040cc93ab18c2499467d8c54a263022c0b081908433037c4c6899109be138c38b8265283650e414f85fd0672531c0fc821922615ba6560834125a63182b73c6d10d9a4282b72c0910321) (ReplayFast.packedGroup 6 0x428c19e879b21aa144c29f9251127224dc30d80bb27be2ecc283844f0a462eb230dc939126e2ec462696fd1775148e26186ff24a21c749da8bae89b3144c29f82ab069222dc45980bb1536136454c844f27be2a5454b852325e6599455145238a060dec26188b3116e1f7c406836d27d61224190814d0d422a4417b871b0b265aaa26cc2ab06925bf4b038aa30fbe367c1b68321152110b63aa834902e213645b993df21722a7c5e98be50332428c19e83a301ca4f143cf87a3176e18e4403887d24ca10b45f684d309864634a208bfb0d8e4a9226cc5130a7e148c8e1845509b22a640fd833d26ba2ec2291ca9f067a49445db44d98692581c3fd80e519f6109c08580d90a4611cc30d8a95179a066428580b907c233bc26c461b81ca56a43d1887d0f3e201c213834902e2042c1d19389085a24fc4a084d3231a186c5eb4bd59526144c3aa9251067a2eaa5e4c1ab17922fd4289833d17aa2fbc50b4bf5839e278a5f7c75524a12f9e51181ab17aa28764fd8b1714ca07ec50e8b230eae2dcc06c8d8126ba2c541908ed297c31d2ca764a1d8cca2c5c2898755143a0c849288b14943b29944fd88ed11d22874593932724d92f7e155834b17d2489a5eac1cf1793460c0d54a238356288c9788aa30eaa457c9124a23944606aa5dcd3ed053d2c963aa915e9543088c8094a2382f2288cb3881fa9447288c512c1792ce1288e511834d040e0d443aa915f209e0c945484a23944649245324a2383f64bf41069293246115462c08550943714f480e49538da62dea4a8c6d326b1253e279841a83573c145128a1b179206ac5118bf5212e20b43f28bdf17fa0d2c8e382071042466c8c684d31002254c592817512a2253c1ab92ed1542037c083833d17ce2ee440c8ec917aa4d3c0b086c097bf254c5928a3f86b605d40cf90b3038d286e4a98a3f1649254e5118a1b17e91da636b82c506310e4684b882121de428a0d5cf05144a288c5fa8be1164a2fe45ef9593104206ac5f395d7154106ae5118bf517c22c945fc8bdf2b2620845f7876917aa11f40d58bfd25e62f240bc96ec83572f8459281ab03322a820d5cf05144a2f845928a2317ea2fe45ef9593104243bc5f7876917aa0e9c23e8da3179219840b884fd12a64a24411879512a2253c0d580df088a5a0455084df240a203c1c8931297f32f845928bef0ed22f54550819914462fd4280915b02ba058c0a68515071a3c145128951129e14cca508821016a43bc40091a508ba111c5fc8be723fa03949ce932b0c7205c45fe955317912f865f78aa11d9a2f828d2d2e12d193b365118bf51e0a289455081750ed22f540b2915b03221b045ef80732bd2564ca3294628ed3288c5fa94891542474c59281751e0a2894416878b234a06440398769177247b44c58aa1144a2f7c06c80b928c60d9c1ab8ecca3db0daca31898b17bd46968d28aa08937059424d51d394463c1455081a903a2208487791a514462fd47828a250a0245bc0c78bc912a64e3c5fe51a582ca2f828c5cead2315427e1018a269e0b288c7828bf4a0ff05944c54f0594362c945ecc1750392474a50dcaa10a022f6450d8bfd1e0a4f445e44f0582f20d448c78be09437140493b83590a66208487790a31792286c9559583201d2f66550834d06922ff45e4921317c1289e0b887d50611288e5138a23039e28925bdc75926b1288e550810b16f6289c3ac8bf9055614f45118bdf01b250ca511caa10216473c5928b7b0e9e2ff45118bd9109e1e0c513875917f20aac19e8bb91d925bf45f3853d0a7625444a783e31e0a18e432c865f0ce619d48d785ff0b721bac20d84210972012c9b990e29e0b547cb3192b901be03fc08d802900e6058499d4bd98e9e2ff43ac810b213d2dee55091cf164a06645ec8bd51e0a2f9c1d180e516f62f7c5b98bf92dfa2ff4367870527052dee072819929ae2dec0b581712bd259c45e44f059542042c9ef8bdf01b202e476f845517f20aac7654bd982162a848e78b2521722f7c06c80b917b22f9c21895e91d952f6685c8bdf0172129c76f846717f1289e5ec8a2714492f665508633234a2fe45058bdf07662f643a78bfd144641fc5f384570c6e2fbc1bd8f9b27564d8c78281a51d6541fe1d1917129024c744058bc909521e8c9c68b7116492f665058bdf0c660ecca2c8bef06f65b6c7ce4a2782162f645fc8759144d2f66550810b17b20aac33291cf23da2c943a7819917fa288cb7e8be720fe11243c1879317be518cace880ea3db28942a1851123e62f7a5ecca250a8214445ef8aa101b22f6284fcbf917d22f9c83f8b2503965bca83fca2517f20aac9798bc906a2286c1a8900e97d3466c400863f2c2928fe93d936c94470d1c51f8bfd14460d1c51f8bfd15420d2c5e4927b17c30cf45dc4a27944a150c2888bdf01b247c45504a23869a2c9250dc1792ce2463c10383251771254e25e8175164a1c14b1a9329274521ce1e986ea8c675bd443989530c66286c8c1834124fe036451296eb144651a42a08be708ce5bf45fc4a23a4fe14dc5f04a1ba4fe11a4929463392a649fc54b927d153e286c24c84690a262a8431986051f41286e4f1927f01b22a5c1a68a9f085e4a3c54c4953adf6254c50d8a23033e27ea511ca1b144e254c93f8a2302ea0d048c18b2494470364b6596e9033e360250dd1831435))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c4df89d4898f26b43ad89bf136112ae38585590ace12ac316852d08ea13fc2958373002a008c6268da70eb641bc83d853301ae208476f919b07e6147a255c4ff130214cc410880117f2466c28f89811196158400e81750f2e4524a08863906ae131c9fe893d095625ea28fc9b127fa25fa263c561003a25544d384ab84ca37b410e829c87df22741f788a30956224426388a511160eec93b88a6898f0dcc98a8719212e2084877888b2146226c4498351284e5b4a255c981114e13f42998821233612ac45296b1112512ae9fe833f113649ec44a43ef9196227429685670ab2199423a83ef114a18b43028425114e3e8462681d0884b13f469543ef91960dcc98a8719247a229c31f918b11265ac444842fd91960dcc21282fd07de224425588a5262a1c6427d84c1098e228c29888212c9648f445344db8e8e49ba263c519002a008c6d596d301a912ae212834111150fbe212837708fe48fc452852b06e631346d388a711361b2c1a5833f062e2254260849b0e310bf62128dfb05fa0c0629681d085fb37ec4658425002a009c011801d05fa0394180949909b623ec25584c507de243c6e5891509fe14c4410919b24ee4ff448c43ef898a14d4410880123360fbc263891887df1b2c1f744db91960bf40728dfb003a109418085670ac2136c706890f11ca087415484c71232198c31f90a51eba19d41188f8e8957232c17e80e51bf6109429688fb08ee12ac93b8918895713140138015003a008c18094990d960d2c7018317232e2452180c0150ab21b4c6d38179253a59c41a8956b1a8a35341e988e5231e353c0ff823d1a6d0bf600e8425004637ec08488cb19ea369c17e84ab060259544ce44ab8a5a1b3c3828cef26510c0617e88cb06924c1a17ec01d084a008c6fd810919ea369c00a856b004e526428f914712323bac2558ecd031e3b9c18082fd1c063b9437782ed0591147e00e8425004637ec0848cf51b4e009c00a949902d612ac263c3591156472c8f844ab803a1094011810919e6232c28f89190d963bac26d88fb074613142558817100e208440c84c712353bae48c88cb0ace158448786631dd5380e26d875311f6245426294209bf7109446591d1189a0ddc23f923f17f214b46778533104220048cd8daf13ba26641a5918d17d2134c4ea84db134a0d5c40c80df18c136be6268daf0682237a6d7c52d19de14cc410919b17f21bcc8c6854b802a009c011801d068252a226dc45d1b510fbe31f83ee884b14b446591ed084a33bc6fd8daf1b4e136c46f88c3123620841a6964b11ae11941a88e0289b710946fd91ed1b4e136c0bc86d306e600541bb80270ab20d446bd918f03fe152ca39819102d24c546528935077624ca2a5c54b1b4d46ee2de90e09bf72f6421288ab1b4e000c19e88f490e31b2c4878e1d069618fca909096884b47b42968015004e008c00e8cef23e637ec46f94a9069e1b2c21286f310e213148dd44258a5a33bc21289b29bf747cc8f688cb24624a4c92989991bf649f2949c199133a26dc947c349284549f61b992530016266431f931523162612929c199069e5054a1184c51b5e3602918d1f30a5a33bc8f685670ac248c433183bb03322674299817110424b2c87780df25420d1c150826512a948c61b98fc512aa0dcc7e2819914f624f28f9d1ed17b2232c00a80270046007448c91f329313cfe0a98f3ea3e71b2c2968cef069636bc47d83a3098a246c18b8821122a20048cd8dfb27aa243a8f6cbd922ea1d1c8f688ab23e30d0448a51ed8a52369c8f651ef8a2a125a8f6c52d19de00540138023003a14cc41090ef23da52a484c819723de22da8f6c52d19de45d43a38533104243bc85191eca3df0d64382852906ee11fcaae84f6a3db0d044cc51d3a352428a8ddcdaf118546968cd93fca2bf0344b7050d78c421a327e5d097104a1fdc41187fd09f613141d183e106f65af4add4fc588ca0344b4b4f058982435a4dfc8cb0ace1584332863f0cc611d483e49a1937e26f44d04ed39f963f1416e8fca9d9b005400e85db0bb202740c94e0d8136177c7064e3ba6924e3270ec373002a009c011801d12064c54a4b4cef99de234c2868507136936061b989a1262a2692677c4ff19dd33ee4639493111533be28084fb136531360ba914697fb0dcc4df931513a92dce2338da8938b1d645b949bd88d636a24dcd3dd1f5526de1b989c5262a27724dac373139a4c544de49b386e600540138023003a52ac98a88da93031b3c3a691ba92c71bfc5fe49438da6532247fc70d07e9232e47f89b51196250c4db85130eaa0cf4928896292870d0446548ff99de26044658cfb11fe05d48a389b9069631344d984c1284226dcb588942989b0dcc98a8c4c99f733bc4c088cb06e6066419e834912c6508c4d9849b8d7a126a677c8cb1b4e000c19e8962989b0d044db4bfd8a56067c9dd4bfb849e59ca5fcc6d30a560604a644bef83324c949c644e789da139c25f4bed89c638725f3c517237d2f96288853e97af1874a4e4bd58a2614fa5e9c09902712f362cb964e97930e84aab4baf816a0a025d6c10f1c75288e0b2818e906f4b8c1b993148b47510c24f92c083ab07542d18836927f0e0c3b14939846a3fa249bc519242d186e31f8a4e8a4718fc62144d9885a49240d5442d97ce288c0d58bc917aa10b43aa84d903f6) (ReplayFast.packedGroup 6 0x232c1b7810b247a58d431c84a30c0a429433783e109fa14cc41187fd07ea15dc8f180371042200495183a52822039c33995bb054e171441d8773068202f2251c4fd0a66208487788db214637744cc44258602232c1b784fd0a6620b43f286cf06b258d431c95bb134611fc1ba8561003a368c04b8e0d001624ac10e834906463fac8d38e8886030dbc2b385610cc60c044ec84fd0a662084b1e92f301be002c863894c8603159c2b0866311960dbc18084ab09fa0dcc1ba85332b762084877964b134e25542128605094626da255c5590ace13f42ff862d0e1612ac299964b104112ae1b98375136e3f2c85289a70ce6147c15383d9013224d2180c5590ace158433188cb09fa0f841b983750c7e14cc41188270ffa215425585ff0c5a18c41fa83fb262a09946cd80b504f6147c1ea83d9024e0c0228fc5b90bbe19dc15389348957232c31f852d06e60dd425589dd0eb6181483d8faf08de04c481b83d9054e177c49a44ab919613f4299882121de18fc38589b71f96269c71684a38982506c05a88df0332428c422899d029a05e4214c0970321109683c90a51f5a19bc098930486df009c00a801d00460dbca4c88fd119610a4212964312311096487842510e110a62b38561121e232c47e86390cc648f4320837306ea56ec85288fb0cde16e41f7c09707b10dbe2b38561121e232c47e836f1bba198a1b7d5531232109431f8e1d1886037c2514103822e0bf44658015004e008c00e89bd07de12ac21488fd11f60f841d184c50206208441188251002466c3fe87f72292037c1b794990947431c476436f8e7a24644de88fb098a13f4440836f231a4ff437a87231c3910a646582fd022e0fbc255873d0a3e0bf408b89bd085226c44d3899d09fa1314298882121de428c46f442985fa045c4de8429133e25ec27e93d088530d34465837306de0e8c26294891042208c412919b2c7a4bcc3fe87f7085225fc44184fd102e12a425192c10dea266498a89850e470dec1fa87230771205ea44882121de00540138023003a4e34a544727848608f4733465180e616e4870451f9b4e0d446c544ab937a1cf4328851f133e269c27e84ab0a65147eadd851e8ca326f432843ef937a232c31c83ef0ca323f4add88fa87df26f41f7899f0c72147e44284c7a91212ae756882087df232c31c95bb137a0fbc24284ab1b020eec32889a6895756ec46143ef8cca0fbc40088210206425c26289a087df18e44de866526b62684328918b134d045e17e88cb004600741f784ab0212131c08b88170a3e18e446587270d9e1d34984834728aa23f448a94112662595a393c639119647f447e891512321bcc393451f8a3e245439e965513b9147e28f887f12321cf6367874d0e7921fe43f9306910b49dc4d8487f869249dc4aa90c71339147eb2a851e902f039447e891524ee246437987270c72147e28f88ec8e4f13f41f09483149e1c9c410849f0a61147e1328015004e008c00e90c7054252641a3933908e321ec8de9656860309942b0801d218e0a7c124821c822f131c00e802302120fbc29688cb06e60dd418084710bb20f64039811701ca1c2c70e88fd002a008c06b88ab0172371c2ff941b11d9045e385851f11fa387427e84c1115614c405c882d0f16045a28fc75306e64c543858817212e147c41095e10c72435c4a04817936626344d5451f931a425c41095e10c72435c45b43019b52147c07283011dd1147e3858373002a008c47e8e1d11f60dec06b8ed91155131e46583ef0a5a0dcc1ba8475098e1c2c28f80e511fa243c70e923d05563f2c84b891911f6209c31f83d510aa4eb228fc4c70a5a11d400e80230212232c1f785670ac2205c77d87470cc63be431f851f1231205e296890f0a3f07449bb44c78a5a11d400e80230212232c1f785670ab218b426386cf0e0a147c77b8817121e26b427e9328902f19043cbd30723fa0d1caa4464191fa181448a451f81ca23f448789152c6a0aac31c90a5257d131e2ac85670c5a14b423a801d0046042446584c70a3e1d6c94a8efb01ca243a297cc61285112ae17e8c4d11960fbc2968373002a159c011856109564c54b3e80d717f2190423a86630a5e14cc4108797135a25fc1a58be88f2f0d5cb588797017222da3cbcedd1daa18fc1a5800a8a5f005401180d70a5a26c44ec88df055602e42978eb301be0d5c63046418956313432096b112a9190625582fd17f20dcc98a967d0a6620848cd864111221b2c1a5872c8c830bf42558373262a59f446583ef0a6620b43f288230ffa20848cd87530cca2fe400a802301ae190c32087970b7222441a5918d238e134c37a8817110a221a40bc36f10fe205a448d6b112791e5e3a9801500460bf406b83ef0a5a009c00e879712fe52a405c8edf29623b823cbc8cb0c82190c17e8373262a59f41f78533105a1f94410919b0ea6005401180d7069646348e386f50f2e221443fc87f06ae3b5a3cbc7530cca0bf4448892306ae176c3cb48918ea6199417e8373262a14b444385d90bb611c449094df1249221e1ab879689570bf41f78c4d0956232c296836f13ba221c4d783e109fa14cc4108823105a466c3fe87e50a3e19945fc89990d960d2c8c6872d238e1bd437b864312660d5c2ed881720ce37b423848178b8215dc2ba83f48f2f0dcc1b7906520da15dc2e0451f93ba)) (q (ReplayFast.packedGroup 6 0xce40ea86970146096c165847d05d626940f681f706d6347c6fa8d7f1bf200cc0d28cbf0f721ef43b087772b3e030c65983f102b24cd46f449a583aa0bac62689a506d637d24d2c47d034a2a6c01980a3197e1ef43bb80c307e24cd41b582b59bf2121c6f441d58d2e028c12d81d51a2635cc6bb8367197e35943de829f0eee59a469a810b03760ad40e841d58d2e0b2c01a88330f4a07540f182211afd20ce05194a28d2f0efc1b58d1f1baa0dac6fa81a500660d9c1b580a304b60b2c23e8cbf0f721ef43d487772cd244e40618113054a0fc46f8869705d64cd46598df91bd2092402181588d2f35941498cf68c1b160c0f543bf84b6269215ac53d1ad1075e1168d6c83ab00d411a81e2800f001c4d681d5006e028c0eb811306d637cc1f9969b220202fa0ebc581198a0fcc2f3860c800f26b40ea80a303b626c4003821f04960dac6598df503ca35fa003c1db136226b40ea8581006e0dc405182cb0b1a075c240847f077e0dac6598d1f1bea044c02682e90bd632fc0fe8dd50f721a5c3e6876d10660ad42ce800717ae17841d9807a877f12c41df4791997e4404b3441d58596076c021824f175e26c40ea8159890e00dc4d680a3034a1e443f88389076626dcb3487750f1a05624dbc10b04ba02723c8c79102b107560ed8baf1362093c2c08371135a028c0eb81d51b9234646de85eb05d20f4c6d689b70d2e1674888826283ab310c127804303b607541748c4d86d6347a0eac9ad014602d427784eb08fe120c25784b103aa018c674802906320a4c05941d5997e1ee43df85eb03ae075434b836b1ba9075641981d50b3a36141e989b69887076c4d884ef09da527c6984bf98216043c04e805f19e12ebe5d782fa8c1b028c386860d10861ed466d4b738cca53ea5b7c4ef09da527cb524aa188fa12b41ec83db081a4cd250ec47d090657124dfc5970dd526f602295ca936f161c34385e0936316944d847b1876e1ec24d6c9ad1b3926c6240847f0b0e4e9203ec057022201f24d7c4af0dd526b61b58d98934f11f4241804105da05a24d2c4ef09da0abc19c49a389d611f426e9353073126862778b6e933f00fc23f8483014e56224c0d0ff21ea46fa4bfc4c3241125ee0a693ea92db137c21e496392aa0decab44961a9ea3b4a4aacc2506f630424a6cf0f05b60b6416e8f14928311240e8493d87664e4a0f2c5eb03c924d62f580a303cb0794881826292673aa4762492b829a4d5a492c34d25ed1d4638295da8c8b1d44322457f806a15fa491c35b1fa91ec601887b0906f1d4c41b49218a0645f2472c7592341232e04294c0914f13f478248a584ea44aa3a4c75526f90e262c083888c9f1d2432748838e0e220a451ce3302051f7613c87dc872b14541ca489d9cca040a44dcdd702052256ab68d049127145caf948918a4e55ca443c1712a312216068959a91071b5cad148818a26503a43fc6d10b561bb2438c6d10b9e1bb242dcf931efe09044228ce91cc521167bf8f9304523d7a40bc5011c75202e32c85fc8ee70aac42d836d09961cf69b487e28e474284a878641842e0c722e2c707267d089e2e282271f7e08b47ed4227844e088481345c59fea3f9411c8fb6846708cc2e290b10486090473945c5846639c47f182451fdd08ce2e28233045608b474742338b8a39ec11990128b8b08a4118822f1d01152e2e2854b2cce08a41188fc08b8b1714adf8235047a3f9a2e2cfb51f66090c7dc454b8442089c550451fa8ea147c334866b1f4d147e7bc86671eed12ae3bd877089470ecc1d844978a023402216c6612d9d0e960b4802902ee4a1205bc507016e05440d3436fa37e0bbc24b41178a2e258a081c3a5022e040c46585670ac20dbc2168663123222ac1b7890f0c7e0dcc00a80270682245470e93150eaa4df447a81691e7d0dbe9cf88ab0a4a369c1a08915084a287208bc1030a4a369c08188cb002a159c01380230ac2007408b836f29c210b44ce866309461d542a58998894718fc7d896fd039e226a216d6b502050dbe1b790bb13390dbe4e2897f16e625ec9cf889b069a03949c4880b0f4622fc0d7c199035d045e08196b502060e94465811706820dbc21689dd0eaa144c928833d12f110b685187a310fa0d24365842d0eaa144c928940b067a25b2216d40b13a90dbe851879f100e0dbc2168425273e2292212c5132da50dbe5b989c506de144cb69842c86df26bc9c489a4822f0d24081852511960ddc23f811711be236c28986ff00b613dc445819725421e7c403842f11ae27145b988c72712230a08bc8df069205c49fe887b22d61c2c08188cb0ace15842ac81b101ca33ec44583f1273e073c31688d70cc618fc1b741038206045c4e883590206045c4e891cb139a0d0446941178206234c1d28909069a045c2128988822f040c1d2890911964e3c3d1887d27fa045c4e644258da60d446d38d7b0006379c494832512d1045e1a6938f0d960cf43d1896910fa252c83a8116874b040c8e788d306822734b58894a86df18147d64301909e50fa08bd40b1391040e08b8bd902050bf627e849f094a56e42984103822e0bf446585670ac2040c1b78301135a0e9433189b10c7e109441092f32cde25fc06f90c7128110962998501118d0e9691e89af2cae20848778941118e428c4bf957706862582180c2fd022e040c21283010d9e) (q (ReplayFast.packedGroup 6 0x4f400389ad034a076467b828904a5086e05f82611ae6075c6b6866b1a26269409e8007135a06940ec8cf7051205620f5c10f0559076608782fa83af02fc0eb82611ae635c43348d13016a0a140d28d77153e1a2c6b441d7817e344c09e8007135a17d40ec81a504ca161c23e820704722a6c2e58d770c5e1c546ba8d69090e102c6b340bf843602fc1308007135a12b425781d7017e09840f58bc727e107ae10d81ed017e04f413083bf03d613b423e84af153622d44588a9f16f6363c3468a9d15461d4c26081ab06d60d9c6f98df5062e15d42f2859f0d9217021dfc0bf077d086e05f813d04c2001c4d6820704ea07e40fb86971a5238940d28bc704351a5e130813d017e001c4d6820704ea07dc0fc8697043607ae0d28d311a5a1e342cf857503d62074893421b83be120423f847d090612bc2588a8715161a3483a874d0eb22a345478a8906ce1304a108a7f04d609b415b821a8f1b11f46988d2d1a46167c99a87cb07e20ecc97746978cda4fc217dd139222e0ab20fecd2d1c62121c70541d7a86e26da05fc0b503ae2ebc09e82610d2e02fc0ea81a503fa0bec70596a5049e212217dc3f30cd2383a0feca8b03da2a7a05fc261027a075c05a84dd09d62ebc21181fd017e06946988c9d1a5a19a417d46978d2e093c05a81d7175e04f405f81d5034a1e34424c47d150e0fcc1bd8e1907a62a0205fc24f008602d426e81d709d62ebc211813d04c207f40d28d311a5a348c688857d03d600dc42388490fd61ddc1c383b317f2283405f8125014233c234bc0b509ba075c2758baf084604f434b8c9d197633140d283f303f91a5e33280b503ae2ebc17d86970f1b38243458e148d2f0fcc70c868b1c690bee05a84dd03ae13ac5d78423027a09840fe81a51a6234b417d8d230afa07aa17dc1131096580a0feca8303da2a5a0ebc007135a09d42fa813d03be120423f8d5d040d04f61308007135a12b4257813d03fa08a411581d70d2e26dc13a85b705f632ca34bc1fd044208a46b042398b0e18c43428d7683af07f41158221016a13ac23e84dd0472344c0eb8ca31ae2522c2118d6707e60a14b23423983fa08b4115822904c2001c4d681df016a11fc2418d1f1bea37cc6598def0066069402182fb175e37a42be81eb1092099c3bb80292272017c67f41fd83fa04f405a84eb08fa137411c8697266a1f2c5d784211b120f3c1228ca68d2f04f411c8d8d03fa345401982611b220b2c6c1857d07e607ac42387eb0f1a44946ca81a505d605546be423983fa04f468a821f04c2001c4d6847d095a12bc13a89b721f216dc6c18d970d0a229438a8d791b2907f609e8d59046a35fa0f5c6690bca0fcc30441d983be120423f8696827b04f40ec85ab03d635b41218d6083d708d411c8dee83b304f427781eb043e098400389ad09da12bc2588289050e1d140e381d9043a018c0fe8265034a0ad65498aa3069e29920fecd65046e32da0ecc13d056e0bc209ec007135a07f40f5821f03be04f40ec85972d2a0ad41b58cb283b306944db81df090211fc0ec85712d2a0ad4666826913610ad623f8483008636ea0ecc4dd09da1c840d280b509d611f42cc81f908462a6c0d58a971c22121c3868e0a827b26dc1208245056a069401980b505d637546f781d9027a0a245d78cff188637a215ac2b51bf1310e050805722720dc487542b589ba13b439080b509d611f46f78baf084637a46f982b50e1a0fcc63b4baf89d611f426e93350f960f3421049b783be120423f85f50b2615c20fec5ab03fa09041228dee83fb16ac0fe8cc1048632ca4d8c47d21f22a6c2438cba83fb154c10f8007135a077c23f84830086018c6a981fc83d70b2c00389ad03d626c464e82411a3d26c60ef847f0906010c03193b883d7077c240847f08fa26946898239046e34a464e82890b56522c6788d230142043c2c281eb0f561ddc05f81d50d2f17d493141d78442075a2bfc22d296509861b5826106ce3792130c007051e26b20eacd2d07e6348a0acc2530a96081a003c36b1a3e00cc0ea8d1f03c2056412d80b5090211fc003827b03f20a042f789b10ae237bc1b381a50b6237946bf8299045a33fc89c82610ee1001e0ea857f1a3e001c0ac847d1ac20d9c0d282eb1bca2a6c14c82b519fe4cd43e5810f08be278a2bfc1d502b2347c01a80a305960d9c0d28de5053233fc08791390afe1dd46f987a92afe1a5a4d2c0350066344a003cd27034a02d426e825b134a0a042758421152e0754165847d136e2ebc17593351c2e387c0038e08975f028c23e8e171c3235a42bf83f302263824a458cbc936f0d9c05a825b134a0a040ea89b71bd616e40ac8243040e094c14a8e00936f16e42578cc6934b07540f081590146096c16584af1362385c66381a5006602d413d8d692afe38843d5867b0eee2a7c15596688d2f07844d883bf86d637ba0eac3bf1bbe0efc68e815906ce37640d28033014602d434b96690eea1dc43da89a51bc6074c0ea49a58fd6096c33e89a5136e0fc42058ddb175e37847978cb1026235025d7d4db136126de12d89b71bc226c40ed827b2a1926de3b087a9059626dcabf8d5e936f17bc240847f03b6164c2b885b11afa08b4a5981d4934b17bc240847f13c6222413d81ed03f226c42b889e11bc216c41168d7c8d2f043c0eac29919f9056612d84ef09da) (ReplayFast.packedGroup 6 0x24e268fcfd71f8609041148e6d19d23eea68ecd131fae3f0c1208e6c9a27344c74b82351d0d344e11d93989a130dd41bb843d0205341615e912c9a030dd41bb810308b24c6267fc64d0b921a4a67ec50312fd1abe28b86fb0d5e1c7267ac37519ea040a66fc6530206337a67dccfd19f63c6a67ed00719f70b6c1668f1899ef57247bf4cf588b210fa679c013004a05a2675d5f122da58243744ccda07a38aa664c019001a05a20bfd34f02fd33161bd83f88bbb10e42ee4cc18b6a4fcc2a54cbd801e517265bc6a90d66176caec4cb1a8623a6a653cabf14e64bf45444ca382223a8a36cc65d0db258d2626c14d17dd310e288854097f3007ca354bf597f20b345fa82d905ba3d1c87a8f8297f33e048ff82d305aa3c0c87a8f9097eb3e0416d8f009423213c3394a0d942228343028a12978f0cc4a038336936f26dc7a482e11e0526de16c82db1df926c64d882e305ba3d224d8cf9105b23d3a4d2c5192be922d637f92f491630afc34f48a5914a08ec1208fc0914b404c11b8fd290930644095818e8e5f05c4a744333887a10fc31c80df06661cba40ec34b27dd1f0e0c8819502ea074219dc70506750fbe25c83ee8f5b189421147a583020d749a8478d9c7247548a7474388aa4b623a0c2eb29e51c0e2be8037070d1c067ba8e5902263aca364c6a90d3d1a5e28c84208c670b0434f462f8a2a485a2eec1030e82198a2e5c45725a11706380870323621d0a2dbc1dd03be0a72286c3bf0d721b9a1dfc58b0b1246fa1cbd66113290ad60bc920c84c3072c2a142398d9e49ac2c486ec8437298c0e58a88838305d40e581c083d70134a8d41d984f606aa0eac1f104f609f431480d682b30a944fa413d89b20d0410d81d9027a05649cf81d529261a8426c86f315262a7c54b834b20e64ce20ecc19d04c10756a4984d90a1a142454b4159ad6a05640ce8aa2837f4bcc406415989b20d040ac820713c606fc26c834b267221d443581d5153e1364379813d0d420cfc54886bd0d762a6c282870f0bfe181454b8511239e2994b7e8a99086211241f193012519075609e86a109b227144a988e5033a2a4c54b8a9506964ce42848875067e4354548897f0d7a2a6a0acc23909b207640ac81eb03a905663ac89c511ca087c09e85250a86063c0c984dd0402333c50a80630dc205620ecc2390eb257c410f8525096212f40bc8cb9108a075626c81d503b20d2c99c9163238d08e611c821f249a076426c8179248e0d448c782b5064a0d0454842b5a01e0d34b7b41d983b2136211cc4d9043e4934191834b248a4ce209ec239027a081c15a81d50c6613640ce89e329264e7c54b8a9f0c0a53442de8677109e469413042b589b20ad41cb81cb2ded0e5e93582b5027a57a410382390646474459396c514c90bee19f8a90856b04f4af4820704720c8c26c834906820db43ef92f304c35ad4551423989b2076410dc17909b207ae1a0833f23922a420ecc3411525075626c834117e904f609e819d037d04f60ce81d503ae278c0ce926b154604f40ea819d14ca13640eb928b229e1bcc53d833f25ce065c26880df01ca22dc4598a9b15222a6476482f7086207cc54a8029098609bc1f587e701660e8487180d883af073c9a341d5827a49ac06e84d903aa073c0c28341029a13644f18a9f1546299429086f32dfa2a642189671152a2a4c365833f02e229ec979920325ce2a44268880d01be059454d84c327d61d7c9748a9683ab04f493580dd09b206740df82f903aa278c0eb80730082021454f88b7154622cc15a8a6505561bcc99c96fd10f20cfc53d92e715321e1c548819701be3b2408e8029016a0facb0841d7a4d6064c99984bb0dd616e417c84d9153e2a8c15a8a652dfa0aac3799339153221e4973885501be19dc871939a83ab0be4319926b01ba0254a498a9f15460ad454b94811532115c96741bf944a2a4a0cec34109b104f626c81750396064c0c78041010a0d040ba818f067e05d409e81bf1166041c081934f02b62a4209ec143033a22dc459802881bb1d649aa40bf86ae4d42057c2dd05b62102003c0bf027a001c4d680af0422099410340bf81ba098425684af0b6e02be05f80af000e26b42fa81df08fe120467c857081bb02fc67580dc815f0374165813d017e26940eb81e30f561ddc1308007135a077c05a8285040e02bc0f5821b03b208e41f981d51c1206943458a9e83b3081c23e858b04720fc40ec83971a4e17740d28a9e8473120423f90890bc6357210dc0b509ba13ac23e86691a62386c0d2821b152e03142118113291633220f5c0b5050a269423e8d2d034a38640f5948b03b233141f88113018907ae23e8a9b0dca07f2057c13d017e02d4142820709ba0b2c4d281d703c61e9c3e18261000e26b40ef84eb08fe11f424182391a5a38bc71293f103d606943d68d09153602bca26805f0052011421195e31c1508e609e80bf016a0a1416589a503ae078c3d387c304c2001c4d68bc703d6081c1b58cff03be11fc24180af289a017c048802881bb0984165813d017e26940eb8007135a078c3d587770f4a44546998e37034a44e46878289051a365c70380dd1bf9086e23e83f107e6383c0ecc58b2d3d075e05f8d77017e09846b981d71ada19ac689813d016a086c0ec8285034a2a2c3448d6883b302fc1308d7303ae35b43358d13134a)))) (q (q (ReplayFast.packedGroup 6 0xd040d59367067a35c45b189cb1ada3624661c3232d8524ee36796350cc2040c32b86390db222540f0957b127522568d78d8084cf0d7c8b082b90d9e05e418e82150a52369cb3094c704ce05841748d0684cf0d7c8b082bb05721b3c0bc831d042a14a46d3966122de064404581252416225413391b104ff1b3c4df94c704fd2f3e8ba82a70e8e2f3c9b3833d06820d9c6c28d711afa59ec6054bcf8d9e58d4330810306b21c140bc92ab2cc2458418e820705860b1410a828b298e55d44df827f979e09fc9ff8cc29b0b0d6438293671b120784b608d852af6065c4a4942312751a965a18b290d4a2d1a6c6cb0d16222c04352c1530d49362636796350cc2040c32b86d9235e4f6437591b11aba26fc2c39439040d36160f0957b11d136069d686ea9aff0d04b6e81aa97cb118c5f2434396ce0d0c59a4d7d867a35e61a08b369aef0d045b34d7586822d8a6b9c341192535c619e8341185535b6615957718b9070613084e30381338e385842509b1075e0f681cf03ae0254671958502b6531cac54d6784ca3b244674c7586a20254aa0820d236e094463a927098470cf46114d3186823222633c6a125791b5e36b831898c3544438a9590930305dc0c9477f801a1dfa4a3c0b90a160f84aeb84329273537423a48cf83da338cac7489b820e518230fc5a50dd913e6abb8bea894b146492840f781ee040a238c09b0f8510ee27084f1083907ceb30861e819f044c7b740c98a5a08e40f980cf157a0d440bc96710da6463c543831d06322ab419282c3146210ec57682a7019207446309491052e2b84aa990170c7e2bc2064c43b02f20d448c786d306320b0c162831d042a233446780c9241652ac0c8804d13025b343ad87052aa655d41458bcf153510ee0bc8351231e226c55640cf819e29c40cf817506ae071c06f810715c210ec576845121662bc2228c6cb06962fa4a05863f104221e4b2c8534887749dc5788ef315de0cee23893fc819f0d24067871906762bb49838ae108764bccb208af088771e0c410884f291214cc56584f908750cee1a4927715e24bcc983882115c252241f184511595033e1a48171019e24e457883590d9e4dc4b0c91cb0c722b845779657104243bc3e88801153656a484c826501be065c26a833b053610ac1578203094a0c2a49ccaed069214b439292f30fbe20845de9489150e2b2c04a85df04ae117c1ed82030972289c37686eb06421d6c35b8aac819f032446688cf24ee1194578889b25e62ab44108ec91de6482c57784ff0de6246c9738acb01be17649e983db019e450244dc33f1de62bba1c7c9390a9507ce1c781f31136251c5edd21d06a205e429696710da6463c941831d052e554c5ed875b2d992f6eb5881fa928f226c93d82391de630fa44dcbdb1661032606483e7034603bcb08461f8da61d4caf8861e83e708e41c7852d1136251c63391d117b20d5c630810703e62fc4081835717b205d40cf8ec904ca486c3ae93510eb60584835965d032107ce083810302020d5c0cf8ec90dfe5ac4b6092f5066e0a240fd81f315ad319e60a9531163d251e5988947187d2fc61a081aa95af02441284947ad62358244dc50104723bcc60a8c3f0a6649dc633882d0fca2f6438c834118ae0d2c8e3889a928b17fcac8489b973e2b5c0d5438f847225141a88179035214b4b3086d3231e0c6418e82c3042a28c40e8889b128e14a438295531bba586414592f5066e0e3c277938a979f0344314827e937f16344df4947867a309c1dd8c24913705e4b38915f03f5187e44d85190ea6596c698936507ca187a4a2c239128a0d0463c4945a47a14646b286b72a6242dc31286150a0225144a38bf1178607ec8ef9449229613145e74d658a020cf460293d1184d358619e8bb298f314040d48c57235226aa30fc61f0a3211948fd96a1083531de222810298eb0134ad34c7381a65682637c3552135319e1a08c90987f0cf41a08c24982b0d045ae4b31867a2cc2134c61904d20a025edd577163d2e463678744969b0d0462b4ad78c4656424d5d0a316b926a6b588bf09303457c54d4645867a301211cc23915ad02c61ad8705033e12ec25c84ad01624bb211ccd6d04722d34b588bda84732b5c11c8c730c8a31e4280898127a230fa4c0c17906a2463c6b0464595ae359c4c08c3f047231ccb2b882121de428c56b4239847231d43ac89ab13524e7c56b87190c8a31e46b28c3f21461e7c3d1878710fa4ff463b92d3238611546338c6f01ca4edcb1d8b908c8b08e463a8ad7135626a43228d6c8473305411c8c78982b359461f8ad703320cf453d8c150e9231da11ccad7047230fc9788d6d868231da11ccad7214643bc3ef83490e9e1b3c4d589a9067a2ef460a8b9124d61bb411c86ad0b9e47349a18d5c9acf31dc6cf8d609acb2b5c4c08c77164a358619e8c149abf58845184981867e3054abb8bda86df260487f836e9ab3512c98b48778de61b2c0b8834f231221d443b886b0fa61c3cb0e9418949f18fc37985090c0a0f8452787fb10d254da4c0d44b130253cc8e24d53839605d40c64d4f8a22485a6a6c27b040d3506024951a9a6f45b438d4d33827200fc09b4d31a2da2bfa696c1030a4e4eea695c2cd05b63caa691c6ff067133d61bb8cf49a3f137c27180b29a27337c14e49399a3e344c6748939203208847f849398446) (ReplayFast.packedGroup 6 0xc7a193c47b06961b2c19e8b3703325bf40b892f32762308485787fb0c7210c42698c11098624bc1d081151ae6306a08ac507090a02e44aa83f681c7099c0eb8a430682251c52691cf1d920aac283811501c249d45a3899513322e240cc834d2dfa0674627826501c6311405c90f101be053c61d90bd2182113c1ef83e90c72197c75691af0f261fec816880f090e0fda0a7c4c300ee16f41bd946321d20f02071d6fd189e26644ca938101c603fc639802881c75bf462782ab2192547c61d86390b7a3ab48b240e18556141c1a586cb064e0664b7e96c302e24bcc9d88323215e1e0c3c987fb0c7218ec31e8931125a2e6426986f5016e1f5c5ca80b9101e429c1fb814f01c6038449f47d788f611241f195dd087a2e3c1d084c3125d0c9e365834b05f20aac5888cc3177a2f7c3ef87e116ae466c3c3872d0c720c9c5a890a728c6037c03b90c116950c9ea8f95dd01be4edc5a5411585960aac10f9541022a2d1c0cc834d033a09940f6827b29a602d419390f10fae03843da912f1ec23ff429e8ff8822b3b241558507090a0d2c365819d04ca07b4ac8827b0bfe02d41cf89db13ba066497993b10f061e4c31c81a7029a0bc415780050406094414f8073022927760f6827b16ae10c45a589dd16a20decaa649dda70231cc065949693b718fc5f48a10928f378452691cf24ea2dac63290a30f361e543fe81ab18562ea413281991d9227744ed85072b2207b42ff827b016a069c0a6928b128e31fc6398d24928f251c6628c85086231b2526cc9314c2473c5038a4d24ea29026ead25705e129361a6847b0d964bcc9d887df0ff618e431f8bbd149a06ac509843104ca07b4ac88a4704f617fc26180b5125e33141d08a491ae7112495c4d07867a30ba649c33d146d320e95e86769487099c242875b14861b4c8798b770b1205e48c24a4384ce075c1a08ddf1486324c4ea89d30016297484b8d7306960cf44168dd5185e1f940cf81751d92471c6ed8ba68aa3425c41190d509821542521c3411bbe290c683831f0982141c19e93d1103a2cdc3788deb0355290e6ef826703ae0d043ad8de50556320c6f39097105a1e2c6f282ab1bda26545214ded8a0e06ac260881d0de237aa2a8c8410aa2122a6f5c19f06ae430a521c9991485320e155875b18ba320c6f3c1d11efd320e1a589cb139a3b240cf817519061f7c5de8ddb1745320e5f48de31905379652c8a410982425ca0a834b0d962084503919b281629346f1c1072d75377e133834118ca377c6f0c33d1865377e1338c9903ae298464b9097104243bc8518b6b105a1e2c15589dd13b6290e7648175033e5aec05f80df2469282652190a31411376e6d480be99872c441918b4698570a9c66141d7890a30ac0eb81cf1abf0d44560c1790da6463c6af492f8d9614849c7817121d9075e1a082671856228c6ed81d7063e2b045a3834d132a002c0e78ec91bbe2e241538f6f125e18e431f8de5189d24be7b88f7b1bfe0a544278f53046219d20ebcc2b04ce0d046ed88a30d960d2c0e785071bc20cf49d88639125e274c6178ec9027a09940eb8ba706465b0c5138203044208ac14f8f491cae010c9f6492f8d964ec431c92f30f261f7c0cc834b039e18fc5de813d04ca378c4978b7f17323b246f2c45701f234cc9d34de3812a4d1c0c9814d02e6069c05a813303b244240f793ec9bc32b040e78b67122606746be81d716220a9c1918f6e9bbf359c09e4ddb9146319464c89db15822dac19e8349214630cc87787df177a04f40eb8ba89857099c1a081ab067a1d6c242826518560d448d58dd8985706ac132875b0216376c6159097104220b487787e517b2377c0cc90a323160d34b1e800b181626544cc863f035a359c0b78b890f020a9c7fe4ddf9bb62cdc6ea8b47122a244c1a58bbd1ace2c42615cc2b18ba324c4e589cd06962f645b192f30fbe359c5de8ba29bb7319464b9097104243bc8518bd916d5376636981792d9a0c626ebcc2d251e30326b9c1990692508c6b94dd596c2002c5b48b671b970d2ca534dc98c5252d26e3c28504fa02d419491a3034d36eeacc94e69b57428c0054da982c25b926d1c51108924a326ced0a12b2107161b181c5283e040c0bf41c586c610b408384bd0389366e95286172409366626f85fc97db2fb464f4d958a0e52b4247815316653646200840f09ed363e13e8d410501362613e952b0501099e93b96b504cd36169fa938a9b0301dc74b4d778cc2040c8d84a35867a28d2655c14d034a32ac0ca4d6d829a0694af64d07867a30aa491c32306422df2133c2670cae07441ac909a912b3574b5c86eb042246ba32bc35b068714bc367892284cf099c32b889526ce0d0a5e7c531104243bc851893b867a2cd21a1c70509821b3c294850724de0d64b1a87470cc214c4081882121de0d0c851800b02f259848b0831d05860b1410a828b23624bd419b808b09de06449c5814d009e175442086a122f122566cf93672426002c26085070a62208487790a31aed195e13386cf24de1d1c6b9431f867a302a13fc3231619099e8ba8bcf26ce1b3c2838747067a0d040d58d07098214c4410882721de215413387051afa55bc4ba897121460d641328c0b02f20c7416182c5063e085413f4267868206ac9b382670cae428c49d46578d9e244c48a96350db218e432b88949a0f)) (q (ReplayFast.packedGroup 6 0x42c3eb81d124ea1adc15583911692317c5e581990982425c99e882d188e1e2c3bed3d72b3a518a1c8c6b70fae042c0e88391267a0c2c3be884985563dd23bec10b0fae074476486b708f25aa43be8849029a4d8443981949093212484b92c5104220b41bc90ef0fca428c8e38b130bbe42748a5484996ca31f40b88bee8efb0d1c1a4921b123222d21c8cb2707222fda1b4c33d16510c9e0708267064e1d243aa849500b64b4c292877d0da605e41a88a2521e60c7410b8c5527ea381c6fe83691ba11df637f85130a0e1df419e819d0e3a28a44fe8b450d42480c36593b1145a204431f897f145e552c515477d867a28e21fbc17507df0d7418c831d0572085489a430b82c20c2a193c0e1064e0cf44ea8267090a0fbc26083f703a228e44fe94151abe28a21fbd09710461ff441090ef067a275438582670a0e0fdc0cc90a310920d348c5964b2c7a45dc9c6863901be134c37a816f0efa06944468a25218e07ea446cbab1806457c85f8c01112a2ffa424cc0d12ee25e44248bba87ef0cf43858267167223c447a8b1522be2cb41fb88a116522126369817906a20c6418e82c50586085410b884887ef0cf447788f304ce2ce484b88230ffa20848cd84c10a0e121463a8b290d960d2c8c6919d2816134c37b86f50c7a2cbc2a892c9034a5afc1fb43ef867a27545198c2d1666259c4b48bb5069a457c60b83ef139e2df460382a70da605e41a88db7063236d418e82c5058616d410a8849a142531ca0d43ef8332141c2428c75180e480c365817125e620449d890af0ff618fc26990d32592266c60743b982ee01fc0c9432784ce038448b92750d6e0cf44ea870b0a0e0fbc2609097104243bc1dc81d1064e06641a6918b282a45dc9c6863b0c7a226444b881f8dea05ac9198550864f425c41687e51042466c385888f111a27fc4fd86cb069646345de872d0dee1bd419389f88773425c41090ef01c20cf44ea870b077206641a6918b2c9658f48bb938d0dea05ac0b787810efa05340d296d90322063c42481fb0262099475f477da12e208c86a84c10a0e433c420848b0142160407586a7103e1df21dcd097104e215441287f710461ff4260927501c21adc3858507113e07ec8af8265114223dc58188f9167a0a9c4708b3f01f2238c59d85bd26ae0dec33a81a5077218e45e483f691c703e404b92e5217e4a442ea83e90cbe2952470cb3d212e209c42a88230ffa121431f83e11f9619d43388b3b0b724cd404b91789143425c41687e510461ff4410919b067a141c365834b231a2ef4396940b09a61bdc37a88e111c62c1c31c863d1612154407c81a5217e0fdc1bd8b04913f49d435b80952cf2227c8af8d672a22383447e892b11f5227e84b88230ffa20848cd84c1067a1c2c2838b1711d6239c49886cb06964634964872d09a61bdc37a8b190c7218f4afc8551128e2c6a44ac37b07ed0fbe49f9275067a27541f78a21114228f4501889f06964bcc3ef8bbd141e56446ce86170da222521f7d2750d6e3b24001833d13aa141c242890503320d344ce81fb22be09944e78987131231045c282a707de312c07c89d10f2620344ee814d034a0bdc99a8933298e05dc42449dd8a0e4fac0d38c37016a025cb0249d1989603e45c282a7069a43bc756938d035e18e40b5816f0f0242fc14f8ffd135a30dc42f84bf0b7a1b8c7fd43ef854e3104b25863f07c21fec42786750ce216e42de93350dd60fbc61b49cf869a066428392030d9605c49798811276242bc3ef87fb0c7218fc2698bbd172e2e4c07c90bf13362e324ced275012a59e44ce8d671b26532c4c482af04061b2c0b88d6e933b06642838bc5125a480c365817125e64b2440893b1215e1fec5e8863909a657e45ee899ba7d6251e1bd81a507ed24165a189071212241459086cb069609946b38b0d054e0c8c5de8ff70fbe1f448cd918d0e5a502c37b86f50c722d5484680f90f720a7c3e68203027d245e49f92750d6e0cf44ea8507128e245c4e79097104243bc851899b133a2f2c8af82651ace2e2c15389d118a203e44ee8347271a05ac504814d034a06444248ec70262063a504cc47098212148679357016a30f49f0809703ee553a4eec26528760a8414d90b70cbe519a4e8cc47133a266c84b882710aa208c3fe893f0d6e1bfc24283e11f9619c461e81f9266a025c8bc85b90b9a295433a90a10c72366485b49cf939e317c4e88bf72a66428c6b390ef174a1f7c5de491796922c9c5b28917123209946b39097162620b415383230fca40447b7836d025e04a41a3941b05420a6c2d8946693ab2f64b5887d7142d274e19e8b3892ab0cf4599494794b64ecc504493f8dfe1b3415f86c89263466c49894152c962f02498cb170d960d2ca058b1c925b2f145f186cb0c7e4ec2467c0952cf2233a3ebd6bb020e040c08086ff06ae067cb6081751d921adc91788b4864f18f4a88814d0aa10c2e0fb82f683b35afc59641d783da19c2070ca4303ae099c1a080e11a0e297464c91cf16ce0d3476489d313aa141c93a800b271e1e6c3ce90ef0f2a1f4c3ef81ab04ca038c8e38ba681c705c4365834d033207b40ec80b5034e053494582f1055e0c2c10193b115ae18e401480a7053d03861a08a4303ae099c526894701c6473c1558485064e03846be834d067a302c1a88ac114363762193c327144a) (q (ReplayFast.packedGroup 6 0x1d649cf88e50682319463f8a6118da428c05c837b0f361ff486683f9190a1e4e2ff84552d111a368ef94ae81bb2dec06e86bb0d9a176c3ac95f12d5e4f1c66f81030d1a46bc309813c8efb18540cc8341192e4a3c6324765a5ba10a2391d35926aa12f435093e72db207440c746c1812a3682353c6d10d9a2f5a31dc0df088118561a08b6a817f02dc30a80be8c4b248c5c28325180d18560cf86ff0ea60d5cb588de32d82040cb1d81fa817f473c05b80bf0c2a0d04369927b123a12141a98dd919264a0c1628175063a287c90e80df2cc214ac283967129220a2414b86250d4221040a98b7f054a0694b3a4625a5321bac9c585d10d0a247a30ad27b1ae102fe5ec8267017e04046b8834119265aec6f180df063e425c41687e51042466c40081750a0e1b2c1a5833d231a471c3968973184225bc26986f70dea2dfc32188190aa230440a686c082030d046f040bf816e378c08180bf17e25aec08083571d9205d4295940d04ca37ac90d82bf09da4d3ca92816103ee0e4467c8d12817f3b240cf81750bb636a4b5780be894f10940ce449580ee518a247c9c511c9123683a875309171adc9aa81fa872309940fb827c86e306440e8808b012a04ac905826b2c6103de07b91c0864f1b4c52540f781ee03b213fc6cb2761069e49f86b70a3242dc31290a90c2a477c2e786ea829f1d545bb86b30a4a369c879966102f21b4c9698351144a0c7410b8c5527ea13bc8f540e18b5e437a05bc0e1029e4b4c28987550a4a02dc133849500b61d24ae1827f00162ddc3548da72cc205e41a88a25034e49343918df684ff144c283833d0d960d2c51a8b350332067497981710ff642bc5a28df709a630642ff91f8829f02dc0708267029e042c193827f03a2141c2428d5f067a002c61484c1179d09fe13f83278fae0c9c35b850724ea002c1a583710982425ca248821104620b4591919b0ffa1f94132933d231a471c5a784d303ae2c3a1b8c34b16c22fcc9798171267a1f7c63d91c717de544c5d04327992a2da484b882121de428c181d275001509feb58925e829f02dc07082670a0e053c19e827f18522edc260909713aa09945e78821166a002c756963d06a247a213fc0b701c2099c0a787d70d6e0cf438585071d9249d400586cb069609fc2609097289220844118a05121a243c4858b230fa2466c86a82651ace0c2c8c6872d161e4fb437a863906460a7c1018303027e0abc3e782f50eca0534420848b0b021a9a13fc34b0d963b245b08a571392271c5f993b104ca359c185863917424fb4191909f053d053e64a8a5f13b2275c84b882121de0cf46188bd90c9636ac5b440b7864e0384133814f05561d249698755092a144c29286ff034e09fc19e819d0e3a1c7c5a286a10bfe02dc6008b290172129c9c38c03089e2ffa05bc33d05561b2c1a589db06e20664979817127621e0c3c9880d109e42bc31d863d0cee1bd42dc86ed097a35b405b8507101e123c246895f0aee130c40d4371965a2cbc05c9387089e2caa13fc6ff05561d243aa84950a260cf40ce871d0e3e2ce44bc8977181a1acc354861723be5b0c19195fb1701069e369817906a22894879831d042e31546e893f4829f053c193810b01c21c2c1338507090a0dc41c881d11abe069c19e827f12ae256c5948199069a462c8a9942d0c7618f440f427f867a425c416878b09820aac28386cb0696505440e919d11e623bc37b86f50c7a32ac2a841a7890a042c0e88d5f0556141c4aa81992dfa0cf44b38969183e301c36592f32d864ec43c98323124618e431d80b7176a09947b0908d0f721ea40f18f4503de069c0a6818f251612ec0b9827e834f203c0d38c17016a57521c8c4852d625aec06f810707222f6c19e8bb108a22eaa1c8c33d17690dc6085848506e207446af833d167206646eb4371ad62489213fc8090051053e07086b705960c9c155810b0e16099c28392750fae24fc0e8839104fe1df499e830b1092130484b882d104e1e2c42a888d029e06641a6918b22a6205c31d863d0dea05ac0c7814d258a4f5c1b8897d0aa1053e08581d10556121447b8b3d11f22c0ca3190a7029e01cc06f8b3b2666064c37584bb0b7217342ea94bb0cea295423a86392d01212635b92750fae1df4185933d04ca042c0e8893f1d920aac5a1898713123104b7e8c4b111a2e140a78c372d520e9c01488090cbe196485095450ae11df608581d10d6e141c5e284c1212e2084411882d104e1ff43c5885512621df406c8b17177e28640cc834d22a64f5c75d84d32c011df635b82ab0a3242dc2ff924b0b721bac33984b926660f8c31c9167088909fe08581d10556141c1a58873267a0c2c446827f0982425c9e8881d105a135c3f2878b238e1df4583427f82160aac0e8830b267a09fc424488da67a099437f80031b265644a84909b1efe34f41958717211e035a13fc2650d960744764847508f20e9cb54827f27625b0c31c83231012035ca848927125200a213fc907121200a4404865f1ede367413f4873821607441558f75021607440fd958506961b2c76482cb0e16141c44684c127a220748ce88eb11ce23a447686f70dea18e431e863f0aa22c740a68873290a11e2446d5850d963b2408589491642252c4968171276218e44398bdd08f22fbc0a6948490e71bfc28c9663226600a407f88908723) (ReplayFast.packedGroup 6 0x1e941ef938b01264cea2a8cd710a0f05d435e816509363b24910819106e61384022848b833e0d5c24544d7987e1c6469884d724f62d3226bc0c92b2620b43f288230ffa20848cd80b9069646349fe91c7067a4dac0d58b9f128a3092253c6bd02ca126c83f819128f61bba21fd15d1aed0bfe35e816505fe126a201d47b0dd50bfe83f947c827f2f6429580b7033e0bfc23e843f24721bfc28b86b50f424c5409f84f7029a0de419e8721185a28e42018501183a4bfc299448bad824d4221fc0b705fe0cf41a08bf11afe30cc35e922109c237aa1f4c47d072a145486d96b287bf05740b1934e86e31b448ef90db25b50cce90b870921b6477cae842ff85fe48e44d442ff86822fc4b6e8c9084cf1b4c17f413f822e1af40cf847d0a561bfc1338517027d099e37f819f193e14ac28b819f08fa1e8498a804f0d6a24fc85b9393221656548ef857103e7173437541d98e8e1be48fb41af868230ba0b6c43f0205054e0ee81df053504fe98a8413216d04561328ec9119d039e08193ec817f375417940b7816e02fc133813f01ce0cf42538153090a04543be816c822b0d349cf89c50d96428c0b88341183628dc472879b0ffa1e740cc852108f6304426194410ebe045461083a109a60f7c22a833282db0d046054153867a4e7c4e2848511ea23c44fe8b2d017235e48e192d30a262cac0ec845509862cbc9c286a115fd039e13380b7017e04fc0a9834d06e206bc8c590970c722084877963d271a037c0b5816d067a039a0b6c753090a59845bb95f10d421aa4100917b05860534518819103a204c467a91ad246d039e133834d212e2084877938d02da05bcb1e80df0a0e06648a986f50dee462c31c9423016e1d4c385813f12b6255c8cb8bab1802500c07386a11806229c9118bfe835f0cf41b8875302a60d34283848512ce25a424586d321e62ddc675965b0b721a841008c0f058628c40e881f3182e25fc490880d183e43bc22c864707d218ec0d7448b92d2259c1b8875302a6141c60390a30f3643548cb8bb5182e1884a0186a10d661aa44bf84d7181d0dc60a98d71067a0eec1a6819928460c7cb309097104243bc9c6816b12ea28945f8848b0d4245ec0a6916f2bde0dc2245d6610da62ddc2e286eb0ba2171c342857104da363a100c1792325054e10083410916255437f8753043e121484b882321aa07ec3108b4528062fb435086b30d5245ec6ca815311ea076426bc5d92bb10e0e04b846b07b508061c1848b04020cf458042018ea612149ac93550d4208040e89361029a33cc8bd89092c7508063a993550d424d6425e85db012a5abc12c8191029a08048bd8621121232da245c33d166d0e0e3858d8d144a1c2c3528dcb12a905463ac9075091504fe13380bf016e04fc0a892750eb22714472939f0c220d0406e8383148230ec6228b8909860dec03b82a5131a518c62787850fee4a1c9e34383869a271447287590a0e1b2c85181710f361e743cf90ef0ffa43543e988070fbe0e0c26b80b9238e2e3c1bd938907f21e4c5cc44d7a14605c436589c508f631a4261892f28820e8463884550ca625b496a4383948e29244bd8a471426292419194f112fd05464e288e5273e1d643088507090a0d045038b51169602e4261837b02a2254c5bb90f316221a84b4141518c2227145a8939f140e23945a580dd1622330c03b87f516ae115474692df20a104fe93a8267016e02fc09f834d03321844283834102a207441c184c12316505484b91530c722904410932d21de58f4627938d01be488c0b5934d1876063c4958c448707074430883411396273462e8a5907062e8c19182a51edd0e0e851879d0fa61e6c3ca861117e20d0476485db03da426c129828701c5054605b8611017e099c5f88341027e0d340cc8ec90596141c24286c109ae13048c59415212e454c31c85e91332264c4ca899710421bd43e790ef2c7a31149c680df02d605bc0b680e7189e116489893a681cf425c41187fd0a0e190c073855102a206943b183832199135e1a689cb139a31745d186cb214605c4191879d0fa60c24132820307220a7c31c93b0872303cc9f694c703ee4f8209fd2750c220b2c1c8834117e22d1c4888b630d960d2c84b8821104620b43e8919b21aa1f948c6872d0e461bdc37a86391622330c8e3836d1f26281c1328fff211a1ee43e6813f040608ac14f81251d2d0e4630885070c2a130484b8821104620b48cd87fd0fca203c1a08bf1168e2d441a5918d09ae134c1c881d1140e471c9eb80b921262c440a6837b290a2d2a1c8d0971042466c3088b4706961b2c3968639122a244c41190d509823b2400186c10722205c37586a11082229c0a68b4b0eca496a40bc6a70d1e506c096812f26650e4613285d10b8e1a14371891f19720e445dc46c18bb61b02407c5070c2a425c41687e510461e54410919b0c2212141a08bf1168e188c365834b231a1cb426b86390f9e074450391c7162207b46e3909a8f9f188c23288851f8a1a3c2ec87ca8c2b18446ba4267817e02dc1338615094e185430887530a0e1f3c3698b772cb61a84ad9833d232e304c7828c1c8f9f185430895b309821f3c19e8c0d069205c440b47cf8c2a274c308c6ff0ea61adc8ab8ec324a2174490c871b09c618443438c9f1a12477a3bec75906a2376230ac10124ea1854283877d138a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c1cd8da72cc205e436985c507d244cc883821306560c6a05cc0c901c6143c08b80b72dc606bc05c834117fa07ec68380bb067a25aa0fdc7551a0d02e628796e301720d040fd833d181625744ac80ba83f7143cb718755063d02e61a096b501721d5496986b50f424c54377816326164ab205cc50f2dc607ec185833d21461e6c3fe8349033225cc6198a372c1a09fcb7e82ab0992134c37a863d1842067413293df2a963ff460d8c110172180c42e936a8617143cb7181fb214643bc3ef81710692066423e833d177a25d44b88c33146e2dfc26c960d2dfa1bc4610843106d21b946ac830b1836313495d436984ca11f48a78e3902c6550c185d3812266353a0fdd0a30f4621f41a4814f067a30ccb778c20835f143cb7183411c3a06bc3aa86b5017607840ed8fe111e106be28796e31af9053e0e795348203026489d40e38192038c0a780c901c6045c05b810100b61c64b5a96490332144c3aa87490dfe0cf40ce871f282e301461385ff04725834979850b0172134c21941018e922cc2071c0b70192038c0ce9577187d038e0648117016e30540cc96b52c920d040ce8c3f191a315c4d589c113863244764879b21de58343ea87950fbe13245de8b9f04ca038a064c117020203240d786b50a2e1d4c0fd830b24ca0e0c19e836887070664280834d2b82454a1b4c1d912ee20da185d265067a23c441b41fba4ca0cf44b38836835f0cf408080c9016e045c0d7875316ee1aa436995f126b259842468dcf19d646b4414826d1b1106be24681af166245a46b241af891a308a0b7c7532c7503260808117016e05bc06481a78da61e840ae966102f24c5402783730dfe0d4418e821525e9059e28b86b50da61bac1df9661262a0dcc3d08883267a42dc8ea85cd214103260648167034e4954280853310420cf46138bb32c7a3ab406f8639218d069e0648b3082df045c08080b7019205bc0fd81af0332140498a83790d6a145c37f81a7069a454c2698a3b067a1bfc5d5933d18021c842ff85331b660fd20d3c1d92b5e066428087a1262a013c1b986b50a2e0d2419e8857186225dc5de872117762e04aca86170c56069c9c941af861624ec1b486ff0a021e8498a804f06e61ad428b834b067a23c43908b152b2a185c315939323be452c0d78b00861707644e941fb92aa56c40cc81fb0c4a0cf460395b516f907ee37f87a1262a0dcc35a8517067a1c844b38bb52b2a185c99e91d5034f477c8a5416f8192308c2808b310a66208487790a30c89059e61180c9a4ea49946cf81670a021adc0d383bb0706592428080c90a66125c0fd8821105a037c18590ef0f16428c9c6898513062e0c62c816b02de3b241538dff2c9618e46248265274e135c0c9807328c61e047b044d783a204bc229941b2c6630d21ddcb4116b62d7c585834b035f1cf45de41a782ce367c28081a7035e0e0e00593d1191d06beb2485010a66208487790a3130a260c62c8bc3127e37fcb258639035e31220d3c50116822d6c481890116be1b2c1a58533104224fc8cd872d281618e45a981af163d059e35b870b136a0e0c1dd85170f424c5486883bf02ce069c0fd86b7056e42dc99e82f30c2e4e4c0ed85cd14a9069e3d081670d6e434428b83bf262a173c98684d71292069a26bcd93134a078491543bb89f20e0e932923d0e1626d46438b591376314cb248c8b25e609fc3ef86390c7e24fc5de8c8117362fac0d7cd9d0da208442e795e48203045c05b838303a2135c0d786430dee1c8cab283bb0ee60d048b7929d02c605e4369833d02020d349838c2129d658e23b9c1170ee6135a1ddc6430dee55943b9833d07751dce3218d7c8e47190c61f46f79ae2190eabb8bf0877728e41dd8a3689af045c26b8d7d0dee135c6b8455186921dca26bc1170706074405b84d708071af40b2907f093606549b08402870715440d783830da605e4b30877d0eca0d44391909a8707190c3c28383067a0d046b88a3b18151e160d7838324ee0402391c17906a20c7418c82170e451df6081852712851c8e0bc82c3058a1c8c3b147658d7258fa3b1ccdf230d1c8e09293ed0d4b058c0c84643822e0e0c6be44a784ca36ea1c1c5510d7a06bc0b2907f09364abc04b85d926760e0a1aac6bd094d06be08b86430d4a35f41aa875b0dee28940d78341067a30cc5bf8351069a0a9c80f43558aa21c8c6ee966106a906be19e81ae8e47190c08b86a51afa1bde19e83410a02474c60546c18662502419b46a58c8635c21aac1790d9e0d54aa98319063a0b14367852908fa19848d98d772c164e2a323c35f2a7a0c546bb46438aa21af432186bd2442126c36786eb0b16138c27083592d8218ea321c75b094f490c253463ba7b218566bb96348aa302dc61f80b7022e49d426bc34116ba31e4644447183c2406a08bd1cf022d10b6367842c872f143c96a84550eb2480437085c70762439a09fc7590a1e48044e2878d077e1bba08bc0b7027e05d437f8397022e1e840ae816309150e5eb5887d71ac104fe09f8bd9016e135c2a8847106820e5c5ec80b7027e135c2a884710682141c2f4831e88e30d042808de32d76141c649833d01be040c1a5897118420f7c2998821105a20048cd87e5231a471c2698b7f103211c460845518aa2135a2f4cde302061b4c0ba835306320b0c18e847d0a5612fc90e819f1bc6) (ReplayFast.packedGroup 6 0xe5a4a5c0851301252617b814505e5251e3689624928b037c90e43cb87965b7a4a1d2bf150525063829133066d24fe1188f52927712ec0c949338c2e42848ef96529263008400981db03be442406b862304f924be27984e3083a09e420d439181f2040c1c84501926224bc7e68500926324bc73682211ce924be7438fcd1f85007e0d1801e92172b7c57d860515f9007e00f890a869f05c41a791e116e924b6730870d1cb91a8e08180f90d4524ae953946f2cad24a62f78662850b0a1414081f922a9232e37496e70e35219617b886504f91bde28c92fa8d47156437b41af82c248b40ca4105820a232a078c3a701e206ba300c6a30c0112ae25580ea924f1aec17b492580ee46ea465c3af1195248e4df82f692430594a6d49198da6596a48bc52b1b4e0fde1c082b902ea0d741fb88f7226a12e404395d2922b059435e849b20fe4aba1e5c6e30795244e48d85bd2b4924460138373262a05a2487c667205524367318f7f02263af2485c26b178d18be23e862e8daf0aec36b478582561e12484c4c324d117a6b3085e8920f12bc3764603805a180a03ec24500f9241600b95ac8ec7072c997463d882e18f2185c6fb06150cce293833282a7054c3b14371895e0dc2481c48512c50fbea5f83ee9203010466648fd825e250247dc6d122e523e618c8d5d0dd523de0838103269d23ce0fb82f7008e09ea478c709274123961a688e491a7005c46948ef802e2afa476c01714f10e3e1c78ce71a3923ae2d8869291d3005c53948e789c64852472c7df124a43bc8cd84cb09923812471c01715f9238600b8a748c771aec9d746158d9e1854356863a91a3084412a48cf848608a47ac438182f20e02462d37b22261bba45ad1132aa21a52458c33f154d22863508cfc81bb037472044a987464e24a6a8807095221e4960431b8da605e418d44f98da605e4512835109f20c7244fc01715cd226600b8af8912f005c53b481f8a0a207a44ac0ff22b122463698c66911f356c150488d8cbe50da442c15b298921fe192904a90e7143cb71485d802e231242bc01714e1212600b89de8dab005c53545b7802e27a2253c4ef22a1033e72b80cf1d6105fea0f817e86831b641ac85b72c6a129c36a8dc9068237242b881f12ac120fe00b834d069629a2419c0170556278a414c017054e0aac4f0481f8a1208e20a5c2c10295206e22084df0a81206613a90f88c6b164c13c863481b3428406c4817802e234205bc6610206077c05b480fa9b646ba3fac6cf0dcd1a7e915869f214105ee0bd968682db0dd41bb816c8faf005c45747cf87a201142f089a30f9b061c9f940d9a8be42a406c47ad8b1e4f223d2c6271b35183e664928a8c17182c2a4860e8f3704aca094795815609cc9e746f98df2505a23cc3b308f11e4e00b89f28f1b010ca794785814e017c08f944f03765b54084478189c6253a321c0430b860f4c23b809d0c86583a3bec4e122451dce27093108eaf138c9af41c782ea071a39fc01715151cee00b8af28bef17dc2d6873b0cc51cf620291428def15ac1bb8d770ded02de14780b68e5f062425f47238a56316a062c04900a2108a060c0c100020312381c067021111ce1d984728def0dd463b46f587660e6a03ec3b700f9170605185c10185190e02f86428b870f4c2e146dd80c609343644641879a43fa2e1c6810c8101f6018857700fa20fc2e146c9807e04b469046b9806e3d341c34645806e0fcc18f90fb0189190e093809c8c83169412792788c7b164498d462590661dc2186c07d061a4fa2301c0a1021a02f22e2c0570f0117068808cbe8a17073c04b84692b1914061158fba89f321fc62a44d98dba1902183c14528b50b7e13283512b5653e410b849885af0b5c16f830689af0d3cb06413f88fa04fa1dfc50f0f1a0efc37541af835e0f5a269c3a126390e5e86d839689330d44132940d218a0b148508d8923b10ae60ad82b92561125e8088365203912560b09516891b188caf3448b83da094a219c75708aa2f52212c34b28150fa683793631dbd0f16aa095772bd10eeeabb800a872f455419b4383869e289a1b7cd09274d0da635d947e86831c24ab340b18a5202c219ec5190f590c7e1f9870286331c1c458430b8d9a1b2213fd21b27ed07ee90d92f4836759e4b1441af86e6515a0cec4b716f106660ef96c682a33a84b5b8111175904fe84890d8822f16d468940e38366452206ec10f1c9103261b180b681774b0c24540b98b8a185205bc5c10e7d005e05b81170192149405c89c50eb24e7c05d847d0a1e219c9008455027e0374369895102f243cc6c2831b06de439caf88397063a5a9c006801701ae0ca468e8d4c81bb04fc35a875910ce1154287920106aa271406e834101c6066419e8c1b181630843978c1081c704fc1a086b50eb20d549cf8c9281bb04fc35a875906aa35f205dc7590a4a02ecb308da721e657c42e8819d0e4648ac44040bb817606742128c3f01ba0d049cf8719138a08e462b8b9f21460a943cf88e50f0e125463540bb86822d740a88b308173038c05d86b901721b4c06485251b4e59840bc90e706a235ec18e8319042e085416190db03f606bc0b192f4835f143c6c381af032107ee287847d0a4a12640a7938a835f42ac1e2809c817702e406480e30a4a1b4c375850f077e38e40bc90e7078611f49f985e1229e)) (q (ReplayFast.packedGroup 6 0x348a1b9c817117225f445c81db03c21d5478b8fe10d6a33ca13ec0171179099e88480ec840f09f40764103a67a03b206ac017156102be270942a804f00540ef93cc804705c41a484c1040d007600a871b0f5a144cb554015803a040c011844d0ade005401380d48047040c05788d30046599400b801d11be005c081801506ee009c2b7837528e2039c46184450c72131c455816dad6203b206ac0e702d9008e057802301aa1d6c2ac85670c5a234c677801d0206005c46b88c711be236c30292950de640dc22982a7118622bc262891b103a208c45f886b216a099a06ac6a3003902be451801c8047340400ec0af003a005c19f88da803b02bc23f80d50206149c6d38373002a159c01380230ab2007400b94a911b622ec24d94ab0a0a122c5228743118e14bc46b862d0c0a4dfc46f834b26721bcc43a887910d62154387867701da0fdc2dc933326c24f6c4c78cce8917009c00b801d002a008c1b9849b2956040c2938da7295215bc2ac88d3212e36bc41088ab25e6185446f40af802e11fc8c1848b11a61c2c08185271b4e00540138023003a222ca5488ab13660d249e088df0d9e193c6cf88d7015e22ea245cde3020511fe0818de303a2035423f81030ace15642458455089e14f4325862d0c62099406a81030a4e369c00a856b004e09ec2b081ed0592244400b852f19f622ea2b0c0150ac21564b1885e11d85192e06a85bb850214d613280ec891711fc08185670ab205b468492d30ca60a443168281850203b223fc10306e60ddc2dd40d5802a008c06b810301aa378c2b585271b4e009c23f82c9091650341ac853512220654325818e8a6b005401180d50ad6040c2938da7004e11fc164940d06b2035c6f185350917040c1bb837511fa4f2ca06447f8206378c00a802301aa035c293847f0ade0dd42ac86152a6214d40e8889d27be438c6b98279052e122c37186e5097e061417b448b8916152c3eb4535802a008c06b8103148a14d43ad91e48a6759f4299464b831214d48f2817502060624522818702d6149c6d3875b06e647bc32580170a5d192e1328eff1ede040c1b9801506ee15ac00e862b0a32106c223809d0dfe318469686c105b6065c1a3896912ca50b447a45358206112c3298d088a5f222c15588d68a3b09dc9544283850603b224fc3e52216106a1c9c6150d76248a17dc351235507d637f86b5262a1c848a6939283570d4426c91ea815f130427d8531105a1f9415580ae82df07d449340af815e0db209ecfcf05c64132076c017027a2a8c076816f06960d34549891d14c904f6076813d03560e4c5328349152605e490782fa827b4414076c0ed027a2a72103c51d177903b60768aa3040e48f40d5420781da2a8c17d88b711661b3c6cf886303562a7cb2b882d0fca484c5498bbd1306081a1fbc6a10e1a320a1c9d36702dd03b60b788b711660e4c1fb80ed14c90fde1c983f7035613fc9e8927515250fde0b788b7116649944c084fb098251243258a9287272a441c986c7093e1b2c5498535105a1f941a88d7b07ee26121c9c16f11660e4c549852f098213144c08a9500a62a5c27e816f27a22f64532452f82de2f6429a93bf14c90e4e1c986d3062e06ac5488535105a1f941a88d7b07ef081c192836d209e0a9c3a98a9e87272a440b788b71166127426084c513022a540bc80530da62a5ca758a99263a2a7c9ba898482df04f454e83f714ca14bc551816f0da62a4c9798821131905be2978aa3027a2a741fb8a6503a20e4c0d5816f1526467c19f898108062a420b7c39310662a540b783a707ee04f40e8852f154629941a6835102f2351a419c1ab07ee04f40e8852f154629941a689e3153a1314a449421098e208454986392c7a0d4406f82a32bd23dc21c9c3f7027a07442978aa314ca0d3454e8393152a522441092f315260d447cc8753153e20cc7b8439387ee04f40e8852f15462a745328393130213ec26094491abe2a4a1c9c6ff0a5e2a8c1fb8a65027a2a740b788b70f424c5491d94eb07262a5c0a084fd27a22a4c1a8818303f514beb20816e87ef378c0b7c13d1532278c54e88b711662624551898d104220b48cd87e507ee0d2c9fe8be9238e06ac54f816f040d0fde54c89891546278c54e898714ca2a4c1ae852f153e2634416878b243a037c1fb8a95276e289410343f7916e22cc1fb8a9112322612297c9e3153a2634410898714ca59fc06f852e931b425cb2b94892b2626040d58a9524762a5a4c4c9e315322a744c3865714c9261e8fe9655260e18e455183492aa62a4a05dc26f0175261619f81aa93070da430a4981802e2a6a4b8c9711c4d25fe00b8899067e2ac24bec017067e23624bdc01715b125e600b8ad492ef145ca974975802e235245cc017117122b600b88ac8737145c38a862b073646fa4b9c01714c520be417907c921f409c487902892e319ac83c496f82c61e824b6c6592d0125ae07382a092cf3dbc1228e5692c7058caaa495f834609ac6914101871a117c08040e781f2039a351c56f0d4525762e79626859b3c9416c82db059a3c3230fc6d10c3d256e81781111df52566915943c92af1ecca2594f3237d132626484d692ab177cb658d0d01364cd4a1240ddaab2037408881131d4d254e2af85cf0da228024a8cd2b207e3cc24a7c08929ed007e00f8397a1b644cc0148335058e) (q (ReplayFast.packedGroup 6 0x6c44b4801708c2035419f8af912462084979826488c3005c4b481b1069614b44ba846115f21d6ca10835509822bb2230c9230d6e20849798933119506c60d8873b0a1e005c2308af9002e0cfcb718ab088c325d4130c75508c106c639d8017036209840eb8af881db1224076495f92be03b21cbc39701d9007e00f80ec925f24bc0764931926203b247ac8f501d9219643280ec9197232c07648f391e603b21a0c34101d91a7e34f80ec8df31be407642df85be03b224cc49901d9123624680ec9307263c0764981aa1203b2353c6a701d9236e46d80ec92fb37ac0764115822a03b21c8c39101d91e963d280ec92ef363c07649479b1203b2488d41701d909a613480ec91fb31cc07648d3aa2203b20eac1d501d922f6a6580ec9167234c07646718ce203b2440d34b01d9207e5a280ec84ff09fc0764813917a03b2402d63101d91ffea1c80ec8fa74f84076479fa18e03b23ced59101d91dbe44080ec8d5f22cc07646a39b2603b2315c76f01d9151e2a380ec8c53431407646278d4603b230cc61901d9185e30b80ec84f309e407641ef83de03b20fbc1f701d909ce13980ec84ef09dc07640d381a603b213ac27501d909b613680ec8197032c07641ed83da03b2309c61301d9188e31180ec8c3b18a407645038c4e03b20f8c1f101d90c0e30e80ec83f307e4076427b84f603b2063c0c701d9033606680ec84d709ac076426184c20c0a1ddd2fd14e909864b4870b002e144423d83bb04c242e49ef8a75159e2b941a684c307460394b0387e70f06002c9db8a8b2a8225fa1ddc9690de6005c4ba8933069a059c764927500164bcc97387df01ca471c5728a8b01da041447a898e869f14d4198430b934a03b2184c62b01d9075e0768755168906c602d873b03ae2264181896912ea005c56d830b061203543aa81b0861325d43aa83088617005c132c16d14e9075e39d81d7002e473c53a41d7903e016c00b8adb069e03b44b483bb002e0d3419f8a7b25e6035426a87df0ff6471c0768a8b04ca075a184c6b7003906c6289801703622b3c184800b21e62ddc2dc85890d421aa49758077151621c435f430986f6140c37f871d0e3e1a842ff8cfd101a204c87787ff212a13541fa41b1a5a6144c1a68017089e2b941f080e501da06c43e98489001605c419089572b520c24a6a82af0f3e080c1d08df70616201c35194110da217349d44489a1e62ddc4a385890d5224420d8c0e50f3a2014a7e81b088c3219c28787a10d6a4c54357848923721c6c02786fd08164e4c47e84608d7f244407644899cde1afc71c4303802e2bb202dc7930e76016c44c801715f60c0c1a7c33f01a90c0e02d88992926005c56d81cf10e62bb41a7814d02c2142c56793eb101a466c9fe8302869f005c4ba80f714ea14248b79347032a002c39f809727fa0c8c5678875069e0dec26190d5055e47d424440d181a203b2142c28501d925a600b8afa92cb0c84979922692af0d2ca0e474f86a207ec1cdc35120c1059e0b3875512fd059e0b3874712fd059e39d81b30e9e1d6c076801715f6059c57684c1212e13ec41094492c7a002c06f82de82cf1ad428b87a102c61d3c06a81b30dfe059c85b897700160e6c30b832111ae221c8a582af12ae25824acc0ed0e7606a40e8801715f6248c41092f30016059c6af474f802e24cc57d8a7526ce1d3c32b49339266005c8e88a7491ef05d46d4818f1296056c47b8941aa5200a2499c725002e29d40e5816d0eb5248e00b90972b2652245768adb24762b3a48dc8af1233235c37541ab8da605f418e4015802a06aa05dc0150175244600a895891fb00544994397802a0e5a00fc015003d0a1600a828491f30054a7248f5802a5a8a37bc0150ded03f600a80fc9197005446548df802a23e21a0c015068105fe00a817e8d3f005434f40d9802a0362407c015101d1c8e00a87228d1b005434642df802a0b7a24cc0150931032600a80c882a700540a943df802a0f7a46ec01522691a9e00a86a691b700546e443ef802a0fba08ac01502290dc600a83708667005419947a5802a1e9246cc0151a6d235e00a91de91ab00549a843a5802a0e92469c01517ad231e00a91ac918700548d946b1802a1ac20ccc015033109fe00a827e833b00540ce4751802a1d4245fc015242122f600a96b883f700540fd48bb802a295245cc0152bb1174e00a85d2916f00548ee43fd802a0ff2459c015298d05f600a817c915f00546ae48ab802a44ca454c015264d228e00a922a913b00548d7488b802a45b20afc01502bd218e00a9204909b00548e64833802a436a40ec01510991f5e00a90dc8d4700548504571802a15c2014c0150051193e5fa89b12c2e26da325c015128118c62c580ae8c4314d4141461585b20b747ee456f802e29b22b5c3b30bc104f609e82dd05b23f622b3c58f2c991586192832114fd15666dc92811a3111fe144813286ef35a46b584f686eb18840764025804a004c010801b2cc252a20d9c1b312fa22e20d9c47f11720cfc0d98373802e23620d9c37506ee005c46a88b9002e0dcc01280130042006c46e88a90dfe06cca548015004a004c00d835103f506ce00a834d11ca005c2b6856903b60c842a88bbd111222b404a81b286eb077c0f083748a5f55ec076448b802e22a223fc1df03b60fde9fd80ec86ef0d6490d4375833e) (ReplayFast.packedGroup 6 0x26455584d307b50b7e0ea8017156a06fc55986f3155e0fa406a801514ce49fc97380df21922aacb7e899483ab005c55a81bf15661bcc557852507d2035400a8a67069a06cc19989e52dfa2aac254851107c6168c55292f314f64b9c3ef819701be2ef4a8f82df0a6a29f432f86590196034c0ea88b68b470ccc00a8017155e0fa406a8ab514ce2794b7e8aab09521b4c0bc85a30bfe368c06580d30ce714d43f145a3802e2abc1f480d5156a005453396fd155611241a681b306a241a43b484d911b512a600b8333154e2abc55484a9154a1b4c1a8801707d203544f282ab002a299c55a834d09f2289450d956a8953005c0df8ab30a120fa406a8605156a1bcc557801514ce4bcc53d87fb10d213541fa870f0df60de43508e3915590cce00b8aaf07d2035455a810b066618e431f8aab01f2115c4ca881a8667042c00b8aa7156a06fc55986f3155e0fa406a801514ce0d343958879100e21544ca9493155218149ad867315560dac22b8f8885bf14448718da3097612b430e8332837f005c55783e901aa2ad400a8a670366144c0df8aab2dfa27948c1875525a62f94b48812915522a9cb4582df154906fe00b8aaf0dfe0fa400b801514ce144c55a81b30eaa0984aa593df23722ab455384f915521a8455281bf19f90fa600b8ab50b462abc67184d7002e123c55389c5155200545338759069a2acc2548aab0a6a11544338aad12060fa22d1c017106e2ad2250d4430b46128496b493b80a62aa241bc0171276208484b8aad036620dcb2b8ab29277005c00a8a6725e658f47568aa5123b037c31c879e8c3f2084b1e852381be1e7a00ac017147e2ad400a8aa5033e0d5c4be816d0a6a1bc45598bc7231a507c43d91bd2cae072c55744258d9610920e0c747268a49b430f8655111504662ff85ba802b005c90f8ab5243a037c00a80d5248e2abca4885e91556148c556401586ba005c00a8aaf0eb2070200ac01706ba06040d9893b123a27940cf921d01be1d4c5599657144a1b4c4168a7d002a0c743c582a5137e0a2408c80b504f524ee4be86ff06ba17a46ec456d88d2025c0e7893b07ad0c662b68318899f05c42674919898a49a21e2c47107890c5618a81aa8c0311c448c401d8eaa007205dc1df01750e6e28286008307060c1cd49b581e6070a4d9c1212bd526ae01e9578931f07744c74921924206ca238c471036526a6a6d81b2866b0d4490d8833066a23c4162857091ff078434d85709163005c4584499836612621d2c1b307490e3e10f838e8d3f140c34f4643849e190a285d4930a150b7e93a82de86e312d41b843ef83020fba463d551266a4d8c31046fb86f61fec40688ff19f90fa61f4906f016a554437d48b5a4ea2ada37dd3350505194e19f89f489af005c9cf88890eb257c437d89f50a26194c35486b309ad1bee9cf86fb08ce16dc00b89c513d61d6419f89e510e61c64462837b11691bee9cf875910ce271424786fa916b414c1b590248df7005c38c89eb0b6e22d4a6f4653a3721c6c92086fb118d135e46388a30e3d134606f8652899f26a426884cf09ad26a629086cb0ebe480a142c8b30509194e22a86530a9d269600b8ac8934709bc014499d802e2b42038c0710051266e19f8a8c8fc70d4418a839b0fc60cc2475c5ab11d5266602f8026932f3dd477481111cb10c6644e8318932b073c4f2499380ee443a086c10d221d1f269ca83888443394472a82211c9d153e9e1844085670c2420f42b18f6a1f2415882b30012153c131498f814e01a4014498d91560ce24c4c95d1115261e35b82f68f9f162c3e74985a68e4d0484542cf930a261c80a900b059e3c824c3c98713120b3c79186671e3d26268098667202d261e8068667201126164c286690cda3cec82282cf20bd261682e8985059e3ce43358f3c930b410c33590468e8b21343a24971876e3a324b4c2351d01091608980bc847f2294122823f1f791fc601b91250fe21de4061c017018510d629384348bbb0a642ee4245848a22924accf751d66043c77441178606045c4594341aaa60d024a9c20d0bbe5452499c017158902e636d9553118602e2491c15d005103c604b845301e1243e454926c9197154c4a9462f88fa145431784f72b022aaa0f1d097155900be01781e2868b005c1a2410d99463a8c0868ec68fc70b0c0144489861216ea230caf70c7e2b8a1e2c48112350eee48789710cda389a132c8d721c906c62ed868e82cf32e414f40f78d9a1b44076c8a30c4e1c82005c96902ce002c0d8879301da016c07b801724ca2bb427d826481ef25a40d8879301da016c296801712ea2be43ad80f706aa29d48cf8aec82cf49d4076c97f12d206c43c9805b12ea0eec00583510a6a50ec0b380ed09f10eee37f801702ce207c56d84fd04ca47dc5764265802e1304a248bd914e906c600b810b036214b413283c501aa0c84192800b15160cfc57c895907750f164b483c506961f8c00543c5836225a400b897524ea002c1e2835515da1304a108af90d6e232a1e2c1b112d214b4499875b25e620844914265836225a4132800b08c21f8c24483c506d91f8e00b8347069a464453a446184ca002c0d88969002e1b4c230834d14ea14ac0c0816709f243cc6fe93f520b5118629684608913005c3ef87e3233646f449185a315f11186085897f06a205b40e88f8484cb)))) (q (q (ReplayFast.packedGroup 6 0xcfc8cf801508061c6206dc0db002e0cec4f340db8e4a0cfc93d81be80e30214014403395060c8c55c4007800e00cc03884ef103213b419c84af000e00cc06d83d1198e1eca06dc00700e211f499a81db0902236c20584ad0b9a0f6a038c00708fa036ca45803300e209cc5b787b281b7001c038847d266a076c24188f5010e2a82038c007006611f499a84eb095e13745d78421079e5a9487a86ea806700cc385800708fa166424084af03da1b148a5403388fa001c2cc8481096201c4019948b03e6001c23e933509da1b94488403380e2001c23e933503b613ac24181d300660c2434b88f5129e1adca95403380e2001c2cc848108fa1b1416584ad03a60f6c99a81db090600cc1cf88c30f2a26b406d81551131036e06d81a51c4900ce038800708fa13bc99a81d3179a13b427584dd006610820e9c07108fa001c2cc848109620f3c0e981f383e61b120e9c007079e12c40e981f385de06420e9c47d000e4cd41e7840d03b61ecc134898882ab337c24640db9b7a19b470c4071800e13bc27689af01b60cdc23e8007266a076c24080710b9a236a038c00701b611f499a948b00a216640ed8baf0196173448f8299052a01c206dc27304ea2eba003c4ef09da190c32e800705de0ba40aa80db03a636e45c381f307e63374139833883e7005c56e41d38766190c32e82cb000e0bbc0f6815501b60dac6d88de91bf21c340d289ad04e633841f98b95002e0a9432241a5868a35243ec415589da197400382ef09ba07cc39040db8cba001c17484ef09da0ce413a8dc506d637ca003c65d03a60bac27784ed000e00ce13a8338800f001c32e81d305d60b2c1d983e9135a036c68c8db91b5a371466e81a500660c7c3f6878f02a90fa632e81d305d613bc276825b0671001e32e81d305d613bc27683390cba001c06d878c83fb1a1ca3b41d383a637341b58df883a71c9c0e9855909da11f426e82790e42206c6e241d38e4e036c4d680490cba076c27684ad09ba07f413c81ed03f21c84705857b0e1a174c1f494d9215a210c3da81d31a06267c1eb8483095a267c4c783d91976360c37c88a883fb160439380db135a012432e864303b613b426e827903da07e42e9872103fa121c38685e707d220dc4cf8cf103a61efc42586070cda349c1e98d28906f120c25683d907ae327437c8837022233c44c78d15115308aca9f4837941a0a9c52e43e9890612b446183d7025e0fa206dc64301b5174e393865d03b611f4241827904e607b40fc88a911861c6441b85d307a626ba2e9c4ed09d6120425683d50ba617f433f8e209187020c35748a988fa12b41ec83d70df2005cabe4837854a0aac5ce481b8e1a005c57747698f761f6c1a247278cba0ecc00b87690ab21c9c0038cec8ed31da4003878d86d633823b4c2cb19ba373468c8db9071200cc91441f383b6120425781f30c4d1c9e2ac800719aa121c672465d8e4e2fec021865d03b6120c25787690b2e46043c686ed2a021c5401487e384d60a023b4c72717f626ba393ca1d2d490d4e27784ed0902120c19b833906a60b2237cc6810b92247a32ec049095a19741ec85df2ced197604d804903fe12bc4df46438c86287427584dd0df2108c184847d0902190cb11872704ea26b41f88cd71a96355468880a30fe1190e393865d08b6117422f84b1031e12bc25882ef0326190c37547278cba117c22d81d109da25f237cc1db090612c447a8087032209cc27784ed08fa120ca4f945a8cbb13ac26e841b04f2107232cc523129205144b080148c5f092414f45a3848e1c9a291c2f7129a005226dc32d06564512269c145005112a64b8905087d3352c68884871aa90e563868f9080e312c4256848300e10cce01f804703290b7e343862083c70d9480f41d981be4a5a06ac34d25e61f7c8e34053a7d64b1c6624015802e005455796b5037d005600b805313ca06fc00a8a6701aa2a941a493072c822aaa06ac7050db654f4b15863923fa2aaa029c1bf00a649dc06a41d5836622a2029c017037e014cb5a8aae80a7005c0ea81e300a62aa441090ef01a206fc3828017002a299c0d9865d0a6a0d642dd8331066e236c0cb82c521322a9205cc7470df1014e00b81bf03aa078c41388550c72014c55684fb10461ff436780b9257e136c55940b9837e06cc00b82a714fa198429a8359155626d41f0864b03de19c2029c017037e07543678639036607645598053155224ac2dc88c30dd5014e00b81bf0a52075400a81e31042200487786390e0a299c0d9839500a62a9c3178197213202e455241e38366425ca449593155a24ec55341d5ac8606fe00b801514ce2ad40df81d5154e522426388210c724bccb1e85231549075600a81bf002e2ad453381d513ca595455583a703c62084979963d1d5a2a9406f8639088a0d4427884f3056b14d419b41e3869a4f8a0eac1bf002e075441081e3002e06fc0ea88212b262aa4029c1b300a5075600a83e901aa005c55a8a672c7a592c75680df23b62aaa0dfc017155e0fa406a8ab5002a299c0ea81bf154a1b4c15a96fd1556113c0bc928909d64dbcb2f90bc856b005c0df8aa503aa2abc4f28995056906fe00b82df15522ad40df8ab327fa21f43f2887910aa1b2c0ea86f3155e0fa406a801514ce0d349738bbd01be29f419989e52dfa0aac95f953915550cce2ef84692592) (ReplayFast.packedGroup 6 0x16a49f98ff320e21bfc6fb85350e9246e42ff900314fa1a849c3872f030a028c0f2898a829f03c4289814f2d1e27820a7ca8501e21bfc3b7897d0e7e5bf44b940f18af2073454696b5151e1bcc4a493fd02e221e443d880722d603c426b8759091e2a0443092e709a22a12078d6b5115a0ccc1fa8457039e053ca4980f1150e2a0cb6d8b6d15010736b5a8a8f151a298c0e6894927fa21e4403856d066650d41fa456d94c614b44e2848f15062a0410d8a530e86037c8a48a84839b5ad493d81cd06661d640f543f58666524c39f8a8506662a3454786f3150614243028a4f07c2186c54387fb0df60fd454083790ad90cce1998579951a49d41fbc33f14f90dd693a801486671cfc4f08a8d151e1bcc296894927fa0d2c365887910fa466c42a87e5067e00544398a870a0a0ccc1ba821b02e242bcb7e92e709aa2a1406f83f71502130c26786fb0742438c01943f790524304864863912850dd65468a8f0de6278439f882912920d2c9fe833f002a21cc543850510f221548cd86cb239e25cc0b890af2dfa4b9c26a8a8501be291454192bf0df618e48608a8086671cfc414836c807f00fc0218620861f0dd40f58759002a06cc29a827b040e1a14181867b0c260c3c12e944f007e22ac3cf829f05420d5c102833307ee19641d282110c9d0e9647f87d6866706cc5fc864f1362523c64d87d6861f06cc29a82070d4e07ac33d83030d0a09ec1ba8753002a481c199879f053e0a8442f864f0dd646041d282cd03221a6c18743a5830a585c31584be866707ac3ac80a70a3a0ccc0ca819301ae05cc1d2451d824226cc3e143f78d1219ec6998139026e147412e86ae86eb188c3ff41eb8f4e171c2bc81eb002a06cc1fb837510710fde0f587a70ffe1a1cb36437586ea0fdc13688d88f4f06cc3d386a70dd920e600b899a8f4f07ac3ff457983d61ffc0d986a726b100062bc9129107220ec3da87a7197e000495941eb83d606cc4a885db03e222e4366935892a307ac29a894712ee1bba0f5c1b30d4e184c1818971002a2decaf886ed0dd223fc0f5895092e306cc35393592a0e0134021897102161f0a4c5ce4d05b63a5a4b8c1b30d4e09e413a93592a0e01344b886870dd925c64b88ede93130cfc4ce4971a00a028c41587bd0eee59a479b411f84ee047c14f495d8516081a4aac329179a159c10343938d9e0e4a4a7c34d11ca0db24a4c01714fd24ee0bc8173059124ae0bb911a82b705cc0ad81908e3b228c38e43f3a0a2415c1f98ece9247229c172935691871554b4e48958dde1bb4368889c911b22bc4ae88d7063121de0cf8357066d21be13d8411040d20561d6888c85a7205478882d31f8d20561708f268fcf0c2410347bf85c20b6c7e84751828a348a395d48b131651ea038cec900e1036e06d89f0899b0ecc6b143bf802e2b921c0c14702820bd2180c58911fd06be38285130e9646e45f0858f0ea1016eb5a801713ee135c296805b239e212426689eb035e16dc180872b13ce1b4c1c083bf0e311cae00b96b513ee135c296805b239e1f9c4244381a53a45bc8688073029a16e48bf4301835e16dc00b918313ea5ad44fb84d70a5a016c8e78849099a27ac28486050de60d34350870f10d221bc8cd8815231a4b0467e89e70d8e1c640bc929d0a1e258cb1c41af802e460c4fa96b513ee135c296805b239e212426689eb0a121814379834d11120ecc48196c9035e1a8438788692336186c395918d13da18e44f387bf07020dba0d7d6a9002e460c4fa96b513ee135c296805b239e212426689eb0c0a1bcc44488732d9206bc4618029112a27b430d83008fcf005c8c189f5099a27ac28486050de622248c4887710ea21e400a90d510d6215443996c90e1e1c6435081af0fce5aa401488c3287e27b447c91589187255441447e7835e16dc9f5814d11a64de2266c017230627d41a68a4524fe27b42db863f0746584c43c88070856133446189e70fce130c38c840312070cfc00a48c382f24a748b786d3008258e2454c1dd2d5e152c456460b82ee28540c8423f847e182a421ce911d160fcc71e4245814600b412248378826572a40dd3312911055601f80a702a9199e3339083210219a481a4667a10a40dc333866d207120663aa83090e351fb62af85570fb3228c18547bf88ae113c2db455b8ab615a43168390803b1d5487990490039166e2eb859a8f2b21c4445478f859209ac0fb80288f1b01ac25f478785d2571a304c94b0c11182e74790f71cd10ec61d8860a89934f4426584c88c13058c491457d812a504a21bc57d07e618241d8d0fd018101ae03593f5086e0ec2393c14328b51be6016807885a30b4479482e11f910b4616982d11e251b660d98029291e1b4c0c1465d802e2a22322c91106121dca00ec51310e20074321c6a90d7d17ee2fd8fd905aa3f1a2fdc2e305a241021c8c1db03be081a14dc35924361c1468286d90a5249d429a834f066e0afc27796431aee07e42fd83910fa60a6c357820f0d9e32e22fdc70512fa5ad40e845e791f253bc01445d39d92252cac281fa8af75a9c397436f91f20dba2acc2cd091b0bc400a40db93ea036c4fb43e9832212f4375433b89be57fa18fc8d70dd907ce08e8787104e564a0e9c5fb0bde081a0d2c28f040d055602f802881b7005c296872501b60744424815513ce49d419f81be82ab)) (q (ReplayFast.packedGroup 6 0xb8c306420387b600120d7c6212a0a09ea044c0890009036e1d3800480b7005c02d89e70c12080c00b805b13ce06bc4fb80171112036c14d827f06e90a6e424834d01b60d443aa904e84ff0c941fa4203a39e036a02dc0db239e005c0d789f706961b2c44480db09ae17a442492f302e21f7c5de80f100b609fc00a83210706221c1018535055e348c4af819709e606840d687a310fa109439689ed0c72179c0f78ad684ff1d2406d405b802e06bc4fb80db09ae17a41a5884925e61f7c5de80f100b627d4329801503da29ec26586f325e621a429a879d10ca17fc0c5870f117a1a841018d170d4506be02d80171112036c0d789f503cb0cfc14d801480b7016c06dc27f01b6005c44481e50bd21d4c45f81ea83cb09fc00b89f113ee05b442488e5069a074444484850e3207940788bbd029e279a242c1d1109209fc00b89f713e2121427d84c12892357c4f3427fa4ee005c4f888890cae074442485e904fe0014a44882d0fca31bc4f38349177a03c41ac870517223e147ca832108ee151400a427f86b21c1400b91cb13ea0cfc00a8ec92d5209fc8f381fa8c1349d4329801487fb09b413583fc8bd307343c945b7852209ea254c4a920a915e600b8a6e839b073400591cb06b2002a0e6c97f12ea0734005456dad6a002a2b3ca3f0015153e3829099032e0ad61ac82b48a8b1b3c32a865b113a237a122c6250489143682a82231fe9115600b8ae881ff14d407f850d040d03fe07f850d0b7503fe4e284550a9e137c02492cd01fe15122b0c2910501153e22a92d48a8b03e406b450d8a8a15842b3850d0cf2115426f933b087915162b0850d0d0a07ac28689c508aa1a1433c854f0a8a26cc26f843d097214d4697827a8acf14342ed84550a1a1a1433c854f138a513c2a2812509be10f41d78e29013a010c3e9456188aa1434342853e8a1b1d649e344d183ba076c228ce1304aa03c206dc01701b510ce34d964d127623fc2d790e487ef19342e3868e800f11f400387ca85c350042b382e11e9e0b9477e42e185c60b8478443b9805222ac3579610812f025c002439b913a43421c2c22f04823f921a1c3dd00090cce26f84f10e3d026e04d8004862f49fc00242618a7a3a7210dca1b1ee107d62a580f083d30a0413d81818b2618b2002c005002e2b4c0c086d506c607d40f48342830307a42db81f50436001400b8ad30d9e060456884ff0e0a4ca4b1589a483eb001400b96b515a507a6002801715a6060446081cd03e9060600b8005247a2b4a002c0050772460c0c04005933a005c002821b131200540f48acb0666425a0f4c3b90805001618b82610009045619f8374800b0ee46af899d062e005c5678acb0a0a2adc37993fd10ea21ac1cd887d0fca21e442a88b11d920cfc1a588c10772474436a83f70e1e1a8421980f1022a260c4a5879d03da1a8c46985b711ea554415795eb05562b1c7b980051dc63d1495f838503d110ce4ce93fd10fa1f941a58317002e2ef456743f78bfe1e745de80f0862f0c5c1dc875923c90ee60c081cb0daa06040e785b7069a005c1dc80150e9221cc93a8ad115962adc37985050d9605c43ea92f301aa14d443480f103da1e7443285ff03161c3c45e86a10406573c35143b9802e23044c486ff0a261d54671871f09f22b3c2ff86170a062adc15588d725e60ee21fac01d01e1098600b88c104c221cc0fa4181802e060455b83f5002e0c5c567821b1bc65aec4d280df08a10fd600b8181156e086c26486d48303005c18b8acf0436060436a8a2524ea03c400a8325054e253a0c0c317292206021dcc84f236a19da0a7ca25029d0e4e2ed836183da096218bc31f002e086c56883610e9a2b4c1dc83f5156e1b2c1a5831709820e4a1fad2750773005c00a831f067e2b421b0c1eb22ea005c1b08393922a2b2a1b0c21b063e005c5688ad30982005ca2183339042466c9fe88b4863f18443a981ea8437005c56641818302005c4d28acf063e208410d8ad306c2067c41a92ec863f005c56690970bd22b2a10dc9452cfd07d64c4801483cb0d349f187252646002c3d0851708fa005c410963d1d5a4bcc06f863f004a1bfc0f28abb0c12149c137909107d6068c05941e58dfe1e8498a804f0d6a145c36988830dd607d42e786f681e3005c29a831f151a0ccca1d821b002e079454793fd10f646f4078865d067e425c00a96e3150d0cce00b81e5151e03c432e835706a20ccc4b9431f802e079454780f10cba05b44b9831f06a20cce2648948863f005c0f28a8f02da25cc1a680f10cba18a40cb831f24ca49d4543942312910c7e1a782af02da25cc00b81e5151e29f418f89490ac2221a18fc17909b2126210dc5791291079600b88ad0d9e5904542923d151a58d431c81e513c207341fb41e58e0a03c400b865d23fa25f453141cd8e0a0d641c9829b1a0a05841dc81fa82bb0804161817906a21364369815d02c61d3c04586a482c7138441987650eb614320aec1790dfe25bc3a7414f82f245bc36983511abe13640ae81632ad61d3c270930f106503c600b814f1506271439f80f10a5a5ad43aa918327be2a3c5f28a8513c25bf410d414f81e21d540a796b5151d053e078814f086603c445681cd0a2637dc30b8503063d07360788513029e552c1f888ad15020984a8e8a8706f638548c18525209217842d585a72232) (q (ReplayFast.packedGroup 6 0x36637590d113dd035e1d180e280fb07ac37788950d76159430988b880db07e418182068073076c2c685c7117500661038019060607ac49880010d19006600c81eb040e0c0c01c800100fa176467f88bb03ba486c268806d0c2101f600c81eb040e0c0c01c800100fa22ec90d806d1f4901f613d820711d6511432680f1023e1402036c27b040e0484095806d2ad901be90d839680db19e414a8450807309ec0968207003211ac31e8687000a04bc0174019800209ec10380d1018e5b4400c879b0c550066103800104f6034431685912da23e94096801908a60014017c9b91cc5006613d80d10002081cb68862d0b22540c00c8fa5025a048c3318eed1efe3ec47318fab00fa3e7200cc27b01a2081c000862d0b1e5b443fa400183a600640008359054100062aa855d0ad2006413d8001019a031c0798359072d006600081d30ad209ec00c802f2a161aba017c00101b200bc00c820703a615942b4855d04f603c401c86270d5e1d6c12e910f205e08dc7ef40398072000400c81d30ad209ec357825d0c5500e606c802f003201b400081d30aca15a42ae855504f6081c2f088db0d5e033412e83ab2976453c3728866805f081c30985650ad21574037800103a609ec091829f025a04bc00c85690d5e083c078802f08d2035a017c0f10eb6558a00cc001040e15942b4855d04f6006400884830c4e184c455802f221614943ad8e23025e355a017c2070be20064008856911560cdc4c682bd04f615742b286270c2601b400083350be6074c2f180e7025e04b4091829f043a087c08880390a1e14dc4aa8f6b211a1ee401787a91cda44f474f402f8f721ea47a882e1005d00e613d820708321d6c23783b31dda3dfc7a88f6b1cc63c2c01c830c8223042c21385cb0eb63bb47d88f6b0b8a398a073c2070ad2006400885f1131a0af42ae85650c4e184c000806d066a074c073829f043a04449c8853b130904463ad8f3729c606fa073c27b040e17c400c80110ad226340a380010ca604840c9406d840e17c42b4827b008e01b400c8145131901b62b481d304f6011c000806d06b225aa037c627040d01b610385650ad2157431381d304f6011c2b4800101ce0a7c19a82070be615742aa80d907720974037806d041e03c408885250c560e3c37185e121ca142a088c1d304f6011c2b4800101ce0a7c10385f301b20ee410780f1066a15743ad838e81b3184c10340d7918608fa000c2070be221dc13d86d50efe2fe4103855d0d4a0cd40e98001053a0a8410e86532bd6263c06b862b040e1b0447986e52876150a06bc2070c26016cb5a800b0d82234c31586e50556078ca66400184f61b545fc86a5040e159419a80d700020b2406c818b059a0052000c6d503a6035c13d8335040e194c14f8ce928261a9429286130be200041ac800b022214f429c890721210446292882f0a76424470b8dbd0cd6386a000c6d503a6035c13d855d0efe0cd41038653053e087467486a5022209ec10385f1043e504c29281d3027e0bb4a61800125f104fe103827b0be214940e986ef135e000684885371eea3e8c7cf8f6700023d2a06bc0d7040e09ec19a86a50daa03642ae805b027e0e3c07882510526514209fc13f04f6081c2f886a50daa2fe42b4805b11e60bdc32b8193033a14dc4cb413f8dca18aa088c20704f60cd435286d501b21dfc2f88569131a011c17840d997f215942f882c9002a14945fc940127ca516c248813e81af18ac13d82070be21a9436a80d90efe2fe42ae852500b60cd42f981d30bc6035ca2d80470cae421c94f82cb053e087410f82d1212212b44d6908d0f721ea41bb853d1a1e33440888dd085a31a942f185390a76401484687b90f52443c0178fde81b31494287813e81af15a413d8565040e1b543bf8bf90d4a149402d83350be2035c00780a7131a0b24b5282f721221b9429c8efb221e044481740d78ad209ec2b282070aba036430983590daa1a9429285552d4a035c29e8539221a0cac78b86f681af081c0e9833504f61b540c8933b01ae15945fc805b0be610f4381910f05a20b2447986e512b50b4616886f785e206fa36ac619040d1a961038619040e09ec30985690aca157406c85f103a61a943ad835917211a9610386130be217cc0e986a512723e9443b81d08d4b09ec19a86a5040e17c42f1945305261b04165887703a23e747a88f6b288e26aa360c5f10aca1b02352c27b17f20cd40e98565053e1a94af582c91e2e0052352c20704f6074c14f86530a0222f4078437780b652ec002910f06ee01dc017465d8aba15542f086d327e90cd60e9827b040e0cd432983510541194e30c944e866b54ec32983348caf011c2b285690aba029c07388db210d0cd60e9855d0aaa09ec19a835103420a74150898f008e148a329c62b01e21b9468e464f84da081a315c25901e208fe11f85a3114a25a473545a98b5216942214625802e29a230dc36b1f11184604c8cf701e107d612981f480e30244038460d85160a1c5c84609a0420edc81345458cc2591423a42e78f920b9a1ecc3d90009132e00b8ae2890b08ac078420988ba001202cc57500b2082223fc04122dd06be310858f035d0fd609b895900b50e9e344875a851b0a3413d415181ce016a099c13302a10dd623f828902a3054402d42af82fa5a6214dc46b000905ee0bd894084ff) (ReplayFast.packedGroup 6 0x16a092c12500b5006618f801887fb0ca41fe41df89520d0a03dc1df0f1d01ae25d806a805b00b403d40e189660382214c47112350fb638483ec86331b3418c43dfa436192a05dc0bb10ed0f761848892835b13740d643db83b622a21ebc3090d2d0ece32f962e813b0ecc04e43d5876611da1cec3b307390e661d98398800b0f5400243d387ae00121e8c44700090f361e68004879f0f3c002438d871a00121e4c45f00090f1e2298004811f023c00243c3879200121dfc3c300090ee62ec80048133026400243ab8b9200121d4c5cd00090e5e2ea8004871f0f1c002437787a200121b9c3d30009020e0418004810f021c0024093812600121afc3ab00090cd61d48004864f005c55c431d802e2aea186c01715bd0bde00b88c885df37f41b58dd083ab0eb4b1b41cd839a1d1c00541cd83aa1c6c1848975039a002cb2287a503a215147d241d58016075435b801483ab0b2c0ea42ed8a6a0ce20c1c19105de26420b1c6d306a250ec90d817912c613643a781830c96058a170c15b00510b462569526859b177c00242bd800a11a402d401d803a2c940d942b588ce0012138c31f01ad025604a805a84371c3406b41f988b600120f1c705265258ac1df41cf8d5206cc35f41bf837e3dea091d3350d6a073c0288123261a1eca091d33500a21664a3691c5039e43fc0ed82e902461c8407b85cd0d3d048e87f81cf0b32076c09141cfa66a01442cc946d03b6073a0ecc289021b043409ac13500b5073e35a80f70dd506fe72f81131d7106e63df81b905b23c4a0dcc7bf1e5906d6135820682af06d40ab87fe836f14347ed41b5937a51ec28181b482af51ec2cc933502ae06d630b86b50c01055e022859928da4cd4a3d86b50e421bf4300403b8076055a0d6c4eb000e106a06ec28901b9053e02888ab106d04fe1ee80050c1239fa07fc1b501fd04f6119825701e1048e2e688a2820b4cd43e5840b07b503fe0db81b9103903960ed81df0fcd035e00b80d7112e04148e840d782462b0c09e88e3037e048c561813d11c61b2c1a48171020203fc4e284d7091e227c56e80e529aa001424e80d6827b49dc0804123820a56da080c105020256dc5614101827e016c091889f113204f447181050696109443d887d233645ac3f28bbd01e206b444b969301be040457a8a0b15ba5a2c0a741ad827e016c08296d6829f00142348bd2827f04f44718123113e226408283732dfa225c09f8ac317be0c8c19080f111ee005209fc123113e226409e88e32dfa225c0828b70827b04f4091889f027e016c0a78ac30db65ad43cb8af4829f0d2498381ac827f2264b5a8af5147e225c09f8ac306920404877854e82475904091805b029e073c0828af503c62b0c26488e2839f238c091805b020a226c44b834d029e1d6caaf414f820a115c50586370a82137ca389587118e3e6a091c1cf020a2264155812315ea07640858373029d0766471810503b2078eb79889683b32b0c1a5810525e603543ef80f106da10c45228321002a21ccac396db1ee5073e09181adad6a2bd20acc44f0009048eb2088990a5a0aac082875b1efd04160ac8ac30246238c0d68897020a06fe2648af4820b056456181ad112e05c4082812311c60d2c26b848f01fe2714002889f2ab62b720d6c1cb15ea0564561812311c60dccb5d81ad1042425cac9948915de2b7400283df22b506b68cd918d0de225f2082c12311c60564561834b113204140788bbd0fbe466c9798425112e378c44f415d839e016a082c1231132238c0ac8ac30d960d2c290815d039e072c02d8897085e0aac0b8920325e6227c40887df020a10c41b68005064200544398ec915de11ec261875f074206b429e81bf2796086a0dfc37307d60f8c0148add114212520d6c159158605740e588970246238c44c834b039e016c217889f08620aac97987df06da0c8400a887327be561c462902482bb048c44c88e302b22b0c1a58af50eb6057400a8321209e0d5c44b81d125e604020aec87102b22b0c09188e306e60d5431d88bb15de20cc13884c109f621dca24889682b3057402d81cf15ea048c47181c9112e056400284c7291218e430f415d8da605640028179021652940ae81ad15ea0744a44882d0f160d7497e831d01e24e2c9db84ef03b106b60ac800502ba227c369812311c6072c44b834d01ca5bf4b038af90f062dec9db80f082bb057451280f082bb05640ae80ff0246238c0e58897069a49d427c835110fe00520aec10b02b2001457a81d1291220b43c58a2501e225149db415982b2225c0bc81ad00b610a44a980f124ea048c47181cf15ea0dcc00a8325129e0a9c100815d15f2571c18741ad8da6048c4718159112e05e408581d1091e2264b7e82ab113e113c6de928882b3072c0e4852b02f2048c36981ad002a06fc25f835d25fa0c74078832502b24874144901920221d6c22e86890792147414041bf8da605e4277835d252e0c741448352835b0dcc48b4123827a06a40918ac32d6a074409fc35f02f21b6c18e83270e0a0b1416186470c1a1d3c4df80cd04f5048e93b8899024604f651f889682475ad457a81a9069205c40e8810121de06b40cb8705056904063ef8821177a425cac9948901e22bbc56e81010009047e13680008223093c3ff40e78bb65abc29a879d03da01b43098c9b1175038e16985f90279))))) (q (q (q (ReplayFast.packedGroup 6 0xa7cb64815480f70034031807b044209cc09982231caa09d472e8e590522397c334800b0d16398a111c07b00c6003411082730266088c7a98eab022609d402d8f5b05223d74334800b0d163d7a111c22f04563dba110c221044608941158f4484470034a438f5280f701ec1118235830e49847a440ab81561f02111c07b030e00347aa4187801a061c7a982351e81061e11482231e8901ee006807b1a7234f41148d4282a70034422407b80c62fec006807b22de0ba418d407b80c6087c5fd858d0006054cb64823b0ad6157c2d393f3142a061c03d82f50dca216a11dc06304e6010c5fd96c913320fd4345885a82a7018c5fd800304e6010c2c6837307ea266411d814102a508ee0318bfb008609cc1b983f5133208ec0a382f50dca3e9211dc06317f6000c2c6815380c60dcc10f83b907963e92006c063047609c410f806304760ac40998273055e054c0068f630482394a0a9c21f00c608ec15881331a8209cc3ee8049055e16342d581dd057e1d042b88153052a0cec07680d7125a09041ca8f8c82a7018c2d5821f04760ac40998d41056e01243a082bf04e6097c0ee858d055e0a84a1d81531aee03b4005856b05520af43ad885a85630abc031823b0b1a16ac0ee821f05120a4cacb83312356362c1588311058a35044bb85711166002c32e82a900b50abe031823b043e0abc15d8ee302661f741398d411ef23d8416580a519b61eec3ed834500c61c347bf86e51ef90aee149909a855f08ec031827199d249d45fd423b855e087c0318f451ede08ec72a8f750b561b7413842af80c616ac29a82070b0e077410f82af05f2097c000857119d20c4c0068301057626c400a43139ec608d47a142f980c614d41038587043e16ac0ee82932b2e0cc40008311060215c44d886d700290abe0318535040e161c13d821f0b56077436e8687001615ac15483c7018e0334ab186e3194a0ac41578d84856332841208d4284e30b7c1b9425f932e04e2116c37505010606138800a81670c7c005409f887a002a031c21f10da08b404f8f771ede091c72a80430302018c18987dd2a0e3abc16582751ec2028c12f8d3b1ef617ac13187bd0eee59a40598efe84bf3d84051804305f243443a090f51eda3bfc15887712cd1027e10f809f10da097c12182411cb6010ca8387dd1d6a09d47b4822d030210dc78380b385d202ca21bc0a32cd20d9c3b88f970f6a0a5465f8fa884bf087c436809f0fba08b40ed8f8b12ce010c0c080632a0e097c3358f8f0b6234ec2f7839a84bf002c84d91e505261a2409b422d84be233c7c5822d1ea9097e7bb893f1edd0606436821f0a6a060404f82a90016010c30984370e8202ce1988293016506064368043043e018c29a81db1ede3d840c083310e823df416e88ab11e210dc7bc825f0e1a1da221bc5930c01060610f804300c6027469e8f611a7e3ddc0ed8293052a3b8c7bd859f0f5e3dd43dc83cf078620f43f58f730aee10dc13c95071d5e00dc1c383f10b7e19947bf96c90052202468f81d10eaa0fb40c044379ef63ddc2cf8f790a3e13ea189c86d013e3ddc7b782471caa010c1188f5300c6087c189851f013e3ddc7b782471caa087c1188f5300c621b40218313046e04b47578f791ef61794005844f292a10dc7b94313862634ea04fc86d09f213fc121822d0cda259c7aa809f0a1a0a5484d450d801608dc7c7812d089e179475894951f0e10de00b8436813f21b410f84ff0486259c021822d1eaa018c6a18d4509f219b42ba809d0a1a154c2af859d0b6216d47c7817902e6342c2a3809f1ec632fc3dc883d0b7d143610f84ff048621b44b3822d1eaa018c10e8179031e142e87a90d089ff0dac7c54313852a0a2c198828106260c44063867289f715d42df44f99f1a090c7d340b383ba09e40998063008620144c688ab09e202cc1ddcec9005108de1dd84f8801b0cc41a88295052607742d58ce90ae600340998bf509f6090411b8f492a3616343ee87d7106613cc2fe88ba89f7390c72b93e9046a1eec72787db0fba0d1449686e51cc513e6347800a85bf188416f85870ad513461dc800a89530ea422c44958c461df2248c00502ae080a0bec17d08c5123e166820d0132095a23dc335097d11e6031809c88ef2714005426180ee09848874475810e2372239d335124e4472237c393001511b614d834288d70a6c005446982ba113462144678c46002a0bdc07f011605d407a817a885f002c21792d888cb16541ce446386be12fa22fd2770015117604a819288b7025c09c4459866a00120f1c447039b03e409a410b859a036c1014101840652e41e9400b8ace002c0e6856d0e76238400b81010bd21b3c27f81e2813b042c04e4457821611ca229c10b08f10f5608583d483a3042c23a41098216042209dc10b03a1016e09d805a826f04dc02d41398272016a1e4c3c900b50f1e1e3805a811f023c02d429b8536016a04cc09900b5020e041805a812f025c02d40d181a2016a227c46500b51136231805a888f113402d443d88b2016a218c45700b504a6094805a825f04bc02d41218242016a217c46d00b5049e093805a826304c402d412d825a016a046c08d00b503e607c805a81eb03d402d40818102016a079c0f300b5031e063805a819b033402d412b8256016a03fc07f00b507260e4805a8117022c02d40ef81de) (ReplayFast.packedGroup 6 0x5c653430b802e52aa167c017227102f600b80bc8183005c06042b3802e2af210dc01715c1084e00b8aea83ff005c46641ab802e2bc20d0c01715ed05f60e8910e82d31cc43ad41498dc64fcc3c641038cd6002a05cc5bb07ee002c05c85cf046e16c400a947903ea0b6c0818f351e6619b478e4103817203b40a485cf046e16bc08182730abe154c36285150da2157426680af0f02106c19c84e50865052605c855f0aba06cc457961e817302e42a980d303fe1ffa081c0ed000a0e3446540b98172107a076c31f011102e63d98620811305240b481030d661e8404492d30172146418481b30c1e05f427584e509e213cc1f183e507ce0ccca4d88d701da146418481ef005205cc109417d8f42146418483d70836034c47a839d02e6026c0c841698a320c2485b81a101a640f40be8149011202e428c83090d6a1c4436f86e50e4e05a490b81ab08361394109c4bf01c208da0d5c405099a13dc04d84b3040506860be8089061206cc1ee82b307ae32f4664804f09d613941f282350052222c36f84cd02e611ea0a4c0890292146418490b72a5613ea0bec089061206cc488871b0dfa1df405786b50d66222ca2d84cd11ae05cc0be414985661ecc27d40ed802a022418487e7129a1b9411b80c5851607d2044c5350a3206cc3f3808903561fb418586fd018a07c40d08819063e06cc07683d501ee22bc40a40c58a320c243f381ab046a0314044814903fe546c3d9833d01a2005407884ff04260aa40594213a0660b5480441ab8612251c3f38597035602240f7839d0342052428c83090366084c38886e50eaa1d4c36f83d500160f8c21180150c1e067447a8483242e10d439382ce842706cc48886fd0f2906ae18486b517ce103414041a1861203441404089841207e43f381490a320c240d986ff0206207c4af8d2309e60684062802929e60d7c0448281081a0f64297949a82d305040b441498292207a0bec33509cd052627d848902061c440d583c903ae032c06981490d6a1e1c0be8d9109061b620bec52b096e04ec0c7414981a6032c0d984ef09d20524a4788f50da605f20d5c1030a320c240d9821b09e60524a4781a3065e0cac3f380c529e622ac10981aa84371bfc081821b0d6a040c2ca839d00a213ea10dc10309f2005408181d70a320c24359821b09d6586c21180d101a60ff41a9813b1a220b6c6a1421ba32a075c184893707aa086a286c68308720f5227fc5bd016513ee29a87e689f318a417683512c2d12ee07988aa894f4cec1ec44a58eaa1292024c0490f811296289815d0a850a160498284877f0efc25f4475897606241014463aa4a217c0438202887b026c1b0443791ae08b21fac1ed023e234c356880f115e326a1dcc7590015044e3ac8112872b1d2406b43458eaa035a19dc35907bd0c6e066805a8627460c06b431182da035a180c75509490a1604380288043154c2ab82848027008400987c104cd0be60ba927105720d74049847485eb49dc077826b018e01b409a8281074e184c34642b784d609b4014889d0ae20b0417a42b1890613ac277961100510a2634385ab0ad5095e04a807a847705dc03f8192832b5b2401481610116065211ac4df264108b60bb846284530c2410dc0d10b7505fe1ab817e83f703d4a1441bf8276054a089c1eb056a0ee434a86930bde193444e86e7256a08a446b406b8b5e128a02cc04b03f5007e0df8153001a08d400f806b02263de47a98665121a1a2c02c8f768227003433281131d6e3aac8f2868b056106fe035828902a501ae11d800b00d609d412b406b801a03c411a822d037e002c15b8f79047607c428f806b121a054c13382cd0dca173c2298f7d0fb2086a035c00b045a06fc11d800d01e208d40a981330a4a243412b82750a3e0adc0f786e30b9e34f403584bf22a205cc0134257845a06fc00f82350556095a15dd15102110ade08986691d6d095e00682568563016475a42898d12243212bcf611ea624d4757422d803e08ec00680f102a604cc11681ef04ea243412b82af053219f42f784391b160a2492786630b5e0f62157c67d0b26102c091948c84af04cc33e827503de10e41ea8525053219f42f784390512493c12b42898e661cdc1ef84a7066d08b62b08132803f0034078823b045a164c0f681ef026601a413382930422083400f427188161bd211dc13304f60a24006825101e108d672a836b019d08be2d2856a84570b3407842298b220012112c5410eb5088e103841704f508861af8a150405061e3e7872a82a7186c7ba407b81e2003603d800d02a608ac1208f5482a701ec0068f53045e3dba03dc07b00c6087c0a9800b044208940c3820705021634111812d0d920aa40308d3d07963dfa111c00d04523dd20c3c21f04461f740c3800d046a3d52112c00d19b1088e03185870442054c03d821f04f62fec0218003044a34f4111823b0ad6027403093f2847708ec0314223844a018c2c38221044608ee1b98f74844701ec7b08eaf014634f41108153043e018c2b585a504463dec3c88efe844b018c110858702a6002c10f82a9044a16942b58096844b00340a9800b05520894114cf8904523d5a112c22100f60034093829e8447018c03d827b17f6000c3e64221801a08820a9c00d02a6088672a8e510452395a0a9c15300c601ec10f868512ee0a041c8867f001a)) (q (ReplayFast.packedGroup 6 0x1a7434c85fb05e6005202cc059042203c202cc34703ba08841308051023e15c4078820f0a6a0cc441982c700b209ea132c8630e8909862c8858b046d03660b28493002a03644b0425b87260052125c207073e09ea110c05104420f341e7862a84570dd413d422180a214d41158221040d08ae29a8051009609ea110c59104e107f62de826083471af4232418791561f5a0bec82f001504f629584e502760344210405180a204f40a7c90301ad052637787b70eb504f60768122821f0cfc06b41058ae6087469d84750aba0ad429e800b0c5a199a028c007266a1af4b718873080605942cc80510dea076c082813b012e06440ad83e902ee0ea401482b7018e03bc68f4105800e141c99a40cf877e1baa041c3bd093a0f02015c70d2065009e1af82e0800f076c0288ec9000e000c015810f005207b42cc8027019e04140a4826d027a020c21b413d83b6014401485990006001c081410581e2002c1548ec9020a076c02880290006001c20684150e7a067c09d853f029e062c142872b0279053e0018007010608b41af86e30405052606781ed01e2076c0288ec9000e000c015810f0052166401382810c32102c0a4810d11ae45420a4c00b0552000c1428187027b16f4813410f8346032c13584130501033e7648623019e041406587e2820b166402881db005205dc0c9828514460e72067c9c500a2188c7648599004e00ac001800703b604ec0cf873d050209b41358029019e1024ab840cf8006076c067810391ae2852067c0cf03760432067c175033e32a40c84083801603c415480510b320e7403b910f08163a0c36186bd1d0a035a033c06301e1009e013802b03da000c0288599000e076c03383c908120ffc041839d09ee22ac0bb90ca80cf03440338134804f01440ed84bb00563b2402880d10006001c209828101e6009a051c8d7097d020e098807a80cf07b4078806702620032033c067000601442cc81db014622ac03080650105028e0688003000e00ac20985ba810703440ed87570c320992033c0d10056000c0288599000e076c1ce8083029e16ea015c02b01460f24068859903b620cc0018051000e033c9f98377026a019c07783ba819f028c01583c901a21df42cc81db10660cd41c680970209028e2cc81db106600ac19a800300a2001c06780a30c4627141d58495019608dc2d682210e4623d409d96c88147033c2cc81db106600ac19a84f509c2000c00380a3062e0dc41d48475097d028e2cc80a30b32076c419802b0751028e37f87050145033e01585990dfe1c141e6820903f2028e3ad84f509c2076c1b886ec80773a1474140358d7a1baa015c59900a241fc1ce401784660a5411b40099cf6040c01a8e931d1a0024748866907ee002a004ce8d1d2e092c73d81031d1a1a1c005802b055200242088453045500260048e7b02063a3474b802b196a32cc71e80cf021e39140c281488013040c7468e971c9600ec1f88411081638f474586e51d2a0b943f88581090e002400b403b827a392c73d8103006a3a4c746868700163a5c01582a908a60f34745817d1cd207f413c8e771c7a028c65f87b90fd60e2401d417d85ce00ea09ec13d1d19040e7468e8f1cf600ac315817d0206002c13a866b1cee09e47498e971c7a033c157810f014614f47458e450aee10e428681d107e20cba0bec17d1cf60a94015417d9cf63a3c748866d001615d431580f103da005419f8e970d063a4c4188847107a44a209ec24b1d2d040e3448e96805700ac73b81031d2209d4315817d1c7a00ac73b81031d2209d47348e8d1d2e1b9474a858305c60f9472281291cad040e73d8103001619a43368e93006a3a3a081c291027a199413f802b1cee096c13a8e9102fa38f408183b0852300ac73b817d1d2e0a4434581d8852305f471e827f01821de4425802b1cee096c13a8e911d2e39ec747857519a63a4c34181d884ff00ac73b825b04ea05f41f888431d1a166402886f50535096e0be86211d1a1a1c31541038e1a00ec74b402b805600d409e802b1cf60d9c1fe402b9d1a3a4c13f8e7b04b638f413d82810146164c65f87bd0eee02f4060802b006e0fc474586410dea3a3c14d810282fb09fc74640359d1a00d40be827f825e395a0bece8d0d0205f4005424b8a7a395a0bec2ab1cf500ee3728e94806b39ec01a8281051e092a01ace3d1d1a00ec01a8e45052205f473b886f0816028c7458433006e1ef43bb80c2806b3a3433c85ef1cf638f40878035088e493c74b873904970d9c74440359cf638f401d810f01821dc43da87750fd61d843d480a11d1a19e42c385a5006a39dc13d864104c63a2c2a4854d006e0e1c2b5821f049652f473840358b0e19e401a948c80773a3433c85871cf638f41f8948d02fa391401d87750f520b3c01ac1fd1cd200d413f8e950e2a3a5a167ce7b1c7a0fc401d87710f6a108a0bec5870cf2523474685ef1c7a099c2d284390522493c13d85dd0e9610cc0be87bd0eee39ec71e803b1c8a0a4473b827b0146190405e80371d1500ee01d82cf1d1600ac956443384ea108e4158e7687fb0a5474443f78d163a5a01dc037059d005e00b803a87cb005c68d4245802e09121f1c0172b790ec600b83b08067005c01943dd802e1182012c01700490f5e00b85a086a7005c485433d802e180a197c0170d710cae00b85c0863f) (q (ReplayFast.packedGroup 6 0x35c481808d0022010409d80a50186378c1ea40c38022030c078809b1302037445e40c3802204ec90d83d10232040c061411982ea088417c82b90dae13640b088db11ce2352081d21b0b7209a444a40c38016004415482210c8a035c09d80c32cae209c42a86770bfe03263b9897c8187132c0d088ef06462f7a052c0c906c6486a046c041002204ec1108a3f00bb1d6c018c03101d90106110805d008214f432280d71306240a020c041003e004202ec011138a002c07882a903f216f402e81190ced017600881f901e201dc02089c5001611242888525011a0174668962d0a860614031405d802207e42248041109e03c403b853d253a0024997805c811b213c6a9927101e201dc004805d86460d9418e96070c4901064e2800b03f21444292801107e201cc2dd85ff0c32010404680f10b7a0aa42a1818b031219dc4d488590ff21e24041811b023a028401b80c30eea1d8446b86ed00c60a242b58dfd1b2e1674191805c811b01042dd8619089214442928267011a235c2a188710af5010629285bb06121864052801b0082024429e814f01a3099cb6489a31301010629289c50612186400d853d01ae17fc005844903f2144400880f10b7a0aa433b884f10b2466c3fc96b5025224942618041013a42ac15993fd0355006e00d8102808345bc369804101a104a606b82f708aa235c9fe8a15063a11fc04e40a58b76186418481f9138a0044094804304ea05044c080a48283002c078809d0b7a0aa412e822f1b8104a627784ed05da12b425785250b7614f4a6189010596120430c85ff00e6271400581f9002207844d388db0dd610a429a85a50b7203c44d682a90cee21643fc80831aa244fc3dc87a9135634d2075c0430101034650a809c811b120445789068113042415d801b11ad020629a886e80c74fcc2b5402f895e12d46c840118022113c017808901a20884018c6b7110100be03180310102004401780d101d6049c04680578a6a015a075c133018203cc2dd81ef04ea0cea060c22b08a100be008844f089a1d6c06880310102002c22383c907e23dfc7d58ebd0cd603047d8822104d21dd401786630ec2049c1088eed0afe3d7a031c0f10062020403140a5a3020f12018c0a5028200441e4844f001600c42de80f103e204bc133844d010207b404485bb0c32235c0a340a5828200441e4844f001600c42de80f1025e04a40f785bb04ea015e19d8359038500c629a83f100220f24227844d010204bc140830901ae00c481a81e5074d00c60978129026200c47238ea5048a3bba018c12f044204c401890011db6091474c4031825e0a042ff81310016055c7608e3f076a015c01880a50416090476840a5814a1ed43bd80ea82af04c406087750ee21db43da815727d239e20abc00b00ae0a9c37c40eb8f5e03ac13185ed0ecd05060088081026218aa05bd0251d0e0edc81a40818452034413482670022111c22783c901ae05042d2924f02ae188443782df0b0e09ac05b828b0dca0944291808d0101055e11480d70282004422783c90b1a08bc0f68902828303440a085ba82a308ec0ca41419206004429a886f0b0e034413383c903da23f4144829f1d92054209ec62301c500460a0830901a2188c008813d068202a4234875a8287260c078413d81a2004409e80c504f504f6068814104ea0144497814302be10ec133861d04d2235c184862300220cdc19c829906b204d4021813d028f1d6c376413d8a4a14446a780e1142a12fc0a38028809b025c1e9401181a21f4c06881410b0e188c028892f0876055c09e8011009a010c0fb927102fa15ac99d83d282fb157c16482ec827b03440a0827500a224bc0a181570279050e07795fc827b034413385870c32235c13a8805000601440af813d087624bc014814305d622120afc4dd09d610720a1c0d1100a000c09e814282af034413381410b0e186446b830903de093c16685cf115e04340f1848101e603bc01484a302e612fc1828e228287099c40280290c66236c1c093f282830344071c0e3083d020692785a5016e15ac372808109a610fa09eca1522a204d2071c0510c4101662de81b6806b014402580590a9608840258237027a038c1308051023e077446b85350496088c3168035061d04f6025805900a208fa071c30902ad02b6349800a80970144055804b0442098402c8051023e51ec88e86f508fa0ea405681dd11ae15c4355821f00a2329406781792d3102b6110805900a23fb2025c05904420144022804f00961404372852281531a4c0be405980b20144078825100a21f4c02880a9015714d411140a9808a088413086f5289e0264055829e80b3088413080510096016414382230dea02a404d80f081530144110804b00b209fc0788293044201440258287023e0844107822104c20144125827b03ba038c05480c7015a04f4292850f116d04f609d825e81c709840ee857100520b1c0c3404b80960114053c1d904f5016602c81dd04420984028811f01e208441078571090209c414d824d014e09ac13b8029052205040a180e30e7a105429284b5096604f46a340e38052051488e80e302be0052053c24b04460a84053898f0f82048494d424d8442093411b841704ee513c150429b80a21f4a148c52311fe0b4c246427f80b203c41ab821104420984028811f03ba15c44be827180a2) (ReplayFast.packedGroup 6 0xe9201cc007001e007c05482370832119c02f80470e6a078c2768039080e105c30c82790c3a004407882a9027e06243c28cc1029222da02fc00f003e08dc20b846704ee034c008805f01e20aa409f825d07b622aa02fc05f03ba02ac02fc00f003e08dc13c82770196004412a829f00be06f408440ab81a6083c4554047800e003c00f823708ce02a401c8011228a0aac6de40398a4a14a401d401f8022007c23b80390276003406080f0807b003c0df80108073067c00f800f015600e44d48471193e133423380ae8073007c05f80470176003c233800b015e00f41399651033200e46a0403d803e011c2338207007a09b400a808d117502ee0cf852b001e01440058223080a1054136808d116d011e007858d0b12161c2c586590a4602bc20f8047017502fe00f800f0b4a03241c8897d0c6220ca055c01f09a1012e007805104ea107a01ec00f007a416c7e882e30dca416201ec00f05b218543728fde803f007c00882ab001e4044013d02f05ba1b94816401f800e007c06b80d3001e004400a802704f20144139892f03da02bc19c80f10e820aa4816870d2051009e00f85b9002202ac29a8207055617fc00a8003000e035c00783f11b7a3efc80890210cee16144d5803d272e21443d590d50fde0e2c1b285050986407426d80be803f007c01387d3002a003c00883f104ea014449781f703da10ec19c80f10e820ba41548f1d20420f5c8164027803e003c00882cb0fa609d4028892f17f6057c21d8337021a32c438081bb027614942888d4f0dc6497415d401f801e038a003c3090a3203b4007801f046e009c39080af000e00be4ae81f4804f1adc076401f81da007c2d286b706121464072800f0e4218c43ec401f801e0c2407685190096106c35b8234801f003c00f80f0801f00bc007841101da07b432780e5004e157c108881280c71994031413d8cca24a2005c13d001507e612d800a83e319942b541eb8cca114a0f3c66503cd07a633284568227044c00541d18cca0742010c0210015078e332822483c30bd400541d988da002a01cc0390015006600c800a835f19940d740e781ce002a0ebc66503d101b6036800a838b07ac00541c3861e002a0dbc6650ab5038633280e08363135c005419b8d1a002a0ccc1b10015045e08b800a832b1a9c00541878cca223a0c2c665079505fe332835282fb344c005416999be002a0abc8b30015055633296d0829319942b141478cca437a0a0c665285d04a6309800a82331d3400541118d12002a081c683001503ae33f800a81bb19ec00540c98cf2002a061c649001503062ed800a814b1934005408d8b8e002a040c6650cc501f6348800a80cb0c0c00540618ba2002a020c685001500ee332875a805f003c06b801f01e21044015c33f0f3a0052013c0ed03da003c20882210d62166c3ec401f8022007c0158027005e08243458077054a3a1a017c01f0056009c07680030022003c01784110722034c00582a9007601dc1ea8cad1d0e1b8c0ad88f511f205dc495952c8077007c0158027001e10441c880ed0d6e0ea41cb87d8804f03b4110803b0016009c2de83d909721adc37540278022003c208839101a6032c11095df004e0f6201dc011041201dc27f82a51d0100ae008800f003e10441c880d30196035c015820900ee01042dc807d0076090c004403b843e0e446578cad00761b7c31582332a5624ac170404180ee0a94743868b1d0100ae008800b0552003c017821f08220e4406980cb04420fc4015804100c258b4743903521e640941ec87b110be3fa2030c75b0dbe14a431590f52a565a9430582e0808300ac017814880570044007802f00160aa406b84110722034c20780cb005601dc1e88397071e0ea4020805d0eb621340ce8c090061017681b870d2075010637286e11ba6374439182bb02765142017c00f082200444e281f9001601dc2de82a92bbe075c06b802b80761b94743401f803e035c0768301001e007c06b816d040a003200fc081043e1c2c00f800f08220e44069801104e600bc23c809d053e018403285c300561a0c03e402b80160aa42de8dc1206240d46e1802b0dbe12fa017c00f0e1610441c880cb002208240fc83c300160aa4142848302e600bc3ad80318a524482017c21f206e1c3481d8ec92a55007e00784110722034c200840f019600440aa87c5133e017c0b9809d0d9208240fc83d10786002c08484bf033600bc0b485f70ccd003e007861d0b75003e1108031011a0104110801104ce09a4007801f02665a141b9868b11ae0174b1583d4803f0234020822107e2029400f844b087201747ce8ebd1f6200dc19585351ed5007e00f800e814b003c052801f811a0104008801f001a0dcc07883d50c460442052c26904ce02340088661003e0034078824f051a173c132400f811a004402085bb0c46002c007875b05563dfa007c08d0022029400f80c100be09a41338863001e58ac084826b0675003e134826710c60234008801f00be0034078800f0086042414685b7102a0992060c5bb0c4602340088041001a03c41109685003e01740758056814b099c046804100220294060886f0c42188c06483d5012607140cc80c2819310b408380c38eb65a12052c08d04ce003407881ef02fd02360208221002204ec046862301910236008804102760d5c110808d0c8a)))) (q (q (ReplayFast.packedGroup 6 0x1c29284b1097a05e40bb8189127601b40b4817d006a5a64082813f0a7a02da00bc007001a14d40048013027614ac1ab96bb02ea21dc07d84ed0e0e045c003820700920a02008c0e712050026008811900124792008c007003e006c00880170362205c4bd801901be002407c80ef01e6132c014914902e64a6c401821321aa4fac0a6818c803f0064093801e8037022c0038011002e06c40d0897b0032037c004801b013e132c8a4880710f202cc06b93fd253a23ba00dc00906350046004846b0022023c18d4011802e06c440b801901de03cc0148009012e57340084019802e002400c842f034100660049429002e06c447481b10012003407880190996027c04a81388033002400680f1003606c41d1801911de133c26182130166100c0a74019869a002400680f102a60024151835102063e6200bc0070012005c1868019004215bc00680f10036131c264863905460c9a010c019001250a200dc00908d6026409c401981be03d40038017061a15bc1a68020802f002400b809f02a5005e00c80170af211541a6801b01be0086b1e88210942060200dc009001a03c401084c7099218e4151831c803300240fd401789fa002400c80df002e11ac04b805b016a00bc298849d256e200c00d87fd263d00be00b84fd1042208c40087fd256e43341d08379009900660048021291220848cd8019005e04b401c9429007900e600480210032522441088230ffa13f401c90cd07c20fec2ff802f025a0e8c400842b0bca0dfc1be801701d20034078802b00120034303884710961db43e38079055a395201ec8ed001202cc94e80d727fa189201cc009016a00be12b81328033131409b80b500310086004846b08b5007e00481528033522441287f710461ff4410880109fa0f8400b935b07f6037c31c85ff0272194411b401790364522005c00712790026008927500220b2c00580090a5a02cc06b853500da07e4078801903b607dc0f08ec9005203cc0bb819105d243d41a780170dd2066c0ca801f025e060a00bc1db0016004416581f90a6a01b40018021050204bc00b808d01d61b8c48f81668043001c08881290c6a043200cc00b00220b2c0fc80f10a6a081c00c8041047d00260ae8008803f09b4094828080130044004927511dd002605980d7067e0054004832301e2025423740098392117c0d080b301ae23a4979833f002a1f7c1a6838306da002c07384850011006e26881d880230054059810e801f085c1a89522801704c40958125001e004400d801f0016085c052829f046e09d40e1400b803e04ac0928131001e004400d800b046e008413d829f00860834402402184ea17d4868858f11fe062c2ac401f826204ac0078011003e002e06e800a803f04ac0928131001e004400d8237003e085c14f827503e9007e095812504ce04c40078011003608dc094839a803703ac3cf401184ce0044030801b00fa04a40cd81c480370324005c281007e002a008c1c5015a1bbc06180a51139003e0958267024a003c0e280210a6a0a044c081290022029445d400f825616ec09280dd025604c4007812b024a14d4008c267032a09ec14f825d0086541c42f82b100061cba007c7d3049e092411b8275053d002e145828f04d60c52003c00f003e001c01e85111886002c23a803903b60144025892f083e10741a1845907ce010c0c5809b11b60a140a58804801700f40078c430016001c00f8011003600bc0fe80f1014e0952017c01b007a003c621818b0a4606e400a802f008a068a017c01b007a003c621818b0a4606e400a82f10d3626a40c48525000e107c0af88db07ea16d402c80f0803700f40078c430a22149402b80070022076c028804b125e107c21d815f083a09a490b861d07ce235c044810d0086006c017862f0139006e01e852500350166005801f001e016201ec0570079002e003800f0015015e00380390096003c028843b10ed00e600387d2805f01ac3974007803e001c20b8051005e00e2003c05f2d6a015c03480a901e2015c00380cb01a6007c30e82771342020446894ff00dd020630e803900ae074c02f80070a4a032c069801b0102197c037408180be11dc13b861d000e149401c80cb00220504040818711ae23d42d79303011102a601c805703a6017c00784770a4a034c00f8011043e0aa409f80690c3a36f400d809d000a12a406d813c80d300e400f802e80af003c003827304f224bc034400780be11dc28885250072007c003800f00220a5402b80f1055202a40d28051035a24bc09f925901561ce40f1814701c216b439740ab801e40ba054c01f001e09e4113405780720a5414c801f03ea017c23b85110a4a00e4069800f00a209e40d681ed125e127c92c80b900ae020202fc00f0022017c1ab81be80bf003c00881bf00be119c0cf853500d3003c19b820700a202ba02fc007001e004402f803b037e1d741398039003e031202fc00f205e00f4007801f0072004415480f120ee19b483d827904a60a5cb5d40478e7200ea01cc00f003e08dc13c80392bee07d4149800f0072007c11b92b9075a0ebc30e80cb01a601ba01cc01f001e08dc2338007015200e4b21803a8073007c007823704ee032c069801100720a74150898f00d204240e5941e8073007c02f803907b6003c00f82370c3209e413b861d11ae007c12986eb0422) (q (ReplayFast.packedGroup 6 0x38411083c3093602b4410882d23361e2c08d80df103a0d9400786eb0dda1cbc35b800905a1003e36386d30d9e24cc0078728806305d42958031095e12e43698463000a01447db403182ea0bfc37586ed01c61adc002802100760262003c047004e03c419280150646009409d81750a56017402b805900e6001c01882ff015a20b43c59273023500c625c86d30d9e24cc00b9593105a209c3c58855023600bc06f86390092110c18e400780e60384003822107860dcc24d80ad105a209c3c58855023600bc00f80df0c7217fcb40844505a2225426f84f10e5e00c401086df0e410166023802701e20c9400a8323004a04ec0ba852b00ba015c0c8815b02c205940568821104e2154017863900b2038400380eb01b603f416883972d02028a02cc0f1221e01dc06484b901b60d7c46e83ef06c60d1c49980810639009e0338047027605d4295805700b202140c8805b027e011c09d8175004e00540f6852b00b2017426280570b7202c42ff81b500c5009e023813b02ea14ac02c80850322016c02e9489105a1f94262806700ae03642dc80b10bfe009c1b68347067e4bb400e80bb07e503660238067010a04ec0ba852b00b2064402d8057027d021602e8047027605d42958059291220b43c5806700ae01cc042818b0122046c08e89a901b2037c05a80ff038e0d1c61c80dd002a0b6c78e40dd935214ac0f6898711a60bc435e803b06b60ca401082831c42442c44a4067800e011c09d81750a560162031c1ed1b520374310404782a6001c023807b01364cba023c153000e011c031807a808f054c00380e101b60884023809b059a0f62023c04700ba03c4033801700ba011c078806704fa054c00380e101b6564c410808d101203bc142805d02a6038402380672b262084046882710aa001c06d822100ae0f642dc801f0bfe011406b80a9088a037cb1e8933266658d2054c2350dca0cca046c6390cc23ab4499406786460232023c05d02a6001c07080db0a4e015c00c848b2b2620b43f2878b008e01cc04d8093010e07cc08d80f1016a037c1588da50c4a471c1a3883f0a6a0f7c476404780ba0064ac9882710aa20b43f28153000e038406d822100ae0f642dc801f008a011c94e8624808f035c00380e1059a59940788047238d017602e80ed0152019a077d6c92cd605145fa80148153015c09d80a906ba125c05486d302760d74a91821502ea017440b80e1000e03ac0838093103902a609d80ed01e2015c477832301f6404202ec0ed01e201740a980e1000e0dcc0c9929d02ea4ccc47788e901aa58ac0d0405d80ae03b407783a9072e04ec0ba852b102e02a40c580f5095a11f4240805d0ae20f4c070810712d903d602b80ed027614ac0ba80ef0152062c1d480f10202443c07a86e32022125c116838506ba0872080c13b01f7378c07040f5a0d6416c1ae832311dd02a60c88373015103be09d81750a5603c40038993031602a68178dbd0dc61b9405489bf0a4503b6055881700ae087c07682cd000e06fc6df8dbd02ea06a4808831f064200541fa8165029a016c069821281db03b410f881700ae04ec0d4852b02ea0c7c02c800720220c8400a83f503da062c31540ed82a6001c04d80eb800e03aa06cc24f0a461b9481740d38b720dec933906f0742447a02dc04f00a2016c06c80d280b30b3404d819101d6080c1a184b9095a016406740eb81c2088406d83d880c7026c94e404786960d24476401d81ae018c023801d02da027400c81bf099203840e0801a80c702ac023c04701ae05b400c4047803a015c1a496b501ae006c4b287490029007606b8047002e02ac00e92f100350076924801902f21494045803f0e924b4c00e8755002a056407890f32092018c1928dfc808f005c06b81a70082130402b8047029a210435090d10b7202c42ff91d906a218a2023c52d02f2063c0b6813a8013011c004406380c60022074c1f10011001e00381eb0011039e004800703cd0396004800703d1038e003847281c3002400381d081bb001c3e04013800e004a069c0070731032e00384908193001c08040c5800e048a061c009000e06ba060c00703ae002205fc00707c502ee003851c8173001c2be40b78012001c0db4033800e00ca059c425001102c6b568008815f0f74004402380460022056c0070a6502ae003897a8153061400440a792260022052c00702fe002204fd33700110276003885c8133001c058408fad160022046c5510011022eb7e800881133f2c004408197d2002203ec00702aa002203cca51001101be5de800880db592c004406ba63a0022034c009000e2dca032d2bf001101860048007296d017e8b8800880bb001c9fc405b800e4c3202cc0070bf1015e155800880970a9c00440498c7e0022022c6050011010e0039137001101060038238807f001c4bc403d8cde002201dc0070a3500e62de8008805f19d400440218076002200fc6770011006e003830c8033001c2b74017800e0c9a008d0490d520ea435f400f8de60c42004c181000e00240098535002203c4152800d002e003c1a88903003201b40b48035077221cc0899019204a0c8c1f140198abe159418c400f801203c4152870b069e006c00782bf1205003e0038535134201941a785250012004c0ab817d0b66003c42f8019097d006e29a870b040e1fa41dc805c8033) (ReplayFast.packedGroup 6 0x4626480490639003691e804e80130144027800304420014b209315001a00240d581ff099203e400b82b28013000c00283c7005600cc0a686a1002203c4469800900290046027800500060f1c01986a1291220943fb801f009600e404f80a7002617fc31c83a1046a0042006c04f0006088400283c7262a109c109802901f2011c078804b001a3bc409781311d8a39f401b80a100ea12aa023c04f000a000c11083c72c824c5410981a1012a014c00a804711de05e436992712a761e1c665404782e2480c3ea83211022255c16a804680a7205c0f68361023e175c4464027809e4d143a386cf0c72195432d802680a3013c00284a4806f028419e80bd006e39f2000c0010625013e00080d680272464009404d811e004a023ccfd0025011617e8012808756ec00940418112004a01fc671002500f6035801280774a8c0094033914e004a016c05f002500ae9ab801280530dec009402187c2004a00fc4fd0025002e00083108013248c00940078002035c28b93150d6a1e84027800b216d000e000800301e2012c0028007019a031c06b8527001200ac8178dbd0dca1b8c2389011064a003400a812b02b6443c014892b0709002629380db012e013406580c90b160ea423e85170d6a248445180f7033a033a001c003000a007a001c21902a600040028007018e02e4b3c80cd01ae0484010802d04e607b40288003262a1b9430791d900521d44004402d8c560944372800101ae08d44ae84408043000400980b92cf2035c29382790a06185c00587130e2a1c5c3158251237e067429185a9029a0f1446b88af01a61a7c495830b05820c1a003c005004203e43108137026a062c04a852301e2001cb3640218002008406280d68043054c002802101b60132010c005004200ac0788095000500ae0258039204d0086002858d0042049404a85a901d1008600281cc801307bc01481730321000e09f836b03bd00060008013008a000c01594cf009603c2000c001000a00b40a9400180420024072833f002a0004078800d005b057400140018e1614d44c081ed025a000403e862a8013002400140218006001415e4009800a10c2001c0130e16011401080090006418c1b5903680071c2c0028021067e0054004835500763b2417780b700061eb40198043023e17cc1f681f703da01a42f3802901e2015403f80f3009604347438ecb1dea039c19e876b0059008638591e521360d6401040338f5a0182018d5930025009e44588d90dce17fc2dc803c8033026c00c4025802633f44488908803b49d429a820100370b0c1a88179144a136424c802102c65b3200cc20304420f6200bc3510dfe18a41a7853509c613cc16281d50c4e1c84405888a8027004c06b816d002e00140558013094a035a00bc01d0032005c0128041004e006c009925501ad009e84b882123162474b1e40258026069c06b401d803a0064264801a803f025c085401d802648f406b4013822a001400e80190e16004c00b834903ca006c19f92f3002a1f7c03780f113061e740f6812b023e01f412c401d800a0724009c01d015602740028013003205ec3b14013ad6a0014009801b069a02740028179002e0cfc97980150fbe054403780c702850076385852d000a027419f80150006100c0a8803b04de004c25883ed018e0302009c45d00f5004607c8444800f1c540614005800e004406b8513000a37dc00380110689001600981b3000e004406b80050eaa185c3ca91d68027001c1ca8011800a240c00e8011000e015c009801f00ca213c877919b004a009a00fc639008a00c400f8799004d00c60f6811f0a1216e40128c9b087a18ac43a87fd21aa21cc44e83f50c020da429a8071029a12e433893eb10120f8410d402783da047c28480450e16007c4288535239e0bec4c1879d0ffa02d403e80430ce20fe421e858f09aa0dec7b282b32132215a012c1ed023e01142dc8c9b087a07d4315820f012221cc44e83f50dd605340c586c701a2426c05a834700a64b040d5401d800a079419f870506b2174c00a4011800e5ad400e800500220cfc00a81ed0e161e7408f807d008618ac0c5816e802300744818005000e009400c894b02a6006c045803f069a0274292805703da3b24ac2802911560fac1d9801123ca34f408f889d0a6e13dc19686a2804b473c0034011a03a407c29e909a800b03c4008800501ae001c02b8039004a0cfc00a80772d6a49d4013890501aa471c05287e110aa007a013c87324ea02fc00b8083008a1fdc429801e804b5ad48e7801911da0114379801f109e466c8c68025120500160788027064a00541918007000a009693a91cf0c4900160788027064600941928015000e004406b96b500ae49d47648033126601e418e815901b60014427808d006a0dbc04983d2800b0114032801f0c7216e401a8004804f00c40034011800e03c43a492d3002a0884192874903661d5428980471b02009c008839707521c72013c02707b1011e3a481b30eaa460c28985250312475c6fe88fb0d66190a018c05729a5009e95a83350d6e1acc0e7400f907e24ca003c007008e04ec00780fb20b5003e023813b02da002606b81e50041001e01380f1000e16e4123800901d6443a004c02701e2001c11e8231048e00e42dc8047064a00541918025027605d4295805d00ae062c04980870062))) (q (ReplayFast.packedGroup 3 0x14d40598347001e0d3c8cc801a8023013c00182210052522441287f7003e012c27f80a7013e004c81186390bfe0e84054844480130f1c0014007809e014400280090022205c265801911de243c0d080af00da1fcc406884f000e025c247927101e2012c0178c630b72142c2d140078746009400382128033132c0278019247a068200cc349009a01b436587df003200f2008c031105a1f944108801001a007448280111d5a115449980430076006603783a101e20b3400c4011809e007448280050062208c3fe801f0c7200d498a801108aa06ac49980210082008ca11809701e2065c37f8535059a0bb401f8787094d) (q (ReplayFast.packedGroup 2 0xe027800b11d20024a44882710aa122c0018027268a15e431c80428007013c004800b11d25224410880111da00b42bc800304424c5442b80330d4200ac0a687d10916001407c8011002e03c4312883f012a234c0c886cb002a05ac16b4009801623a400f8005001215e4010800d11da0124a4180450e5a) (ReplayFast.packedGroup 0 0xe0014001815d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35636 : (runProg 6 (evenMask 217) (s35636,get4 s35636 0) p35636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h40 h64 h76 h78 h87 h88 h92 h93 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35636 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,Z7613,(R u1 Z4 1)⟩,⟨Z934,Z4778,Z934,Z934⟩,⟨Z1973,Z5590,Z1973,Z1973⟩,⟨Z2745,(R Z6606 u40 40),Z2745,Z2745⟩⟩,⟨⟨Z173,Z3906,(R Z7845 u64 64),Z173⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5079 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5838,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,(R Z6824 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z343 87),Z4230,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1366,Z5195,Z1366,Z1366⟩,⟨(R u45 Z2333 45),(R Z6132 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3143 109),(R Z7177 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4488,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1746,Z5351,Z1746,Z1746⟩,⟨(R u49 Z2530 49),(R Z6364 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3388,(R (R Z7343 u16 16) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7667 u40 40) u88 88),(R u65 Z29 65)⟩,⟨Z990,(R Z4808 u22 22),Z990,Z990⟩,⟨Z1993,Z5636,Z1993,Z1993⟩,⟨Z2775,(R (R Z6670 u40 40) u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5100 u22 22) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2214 43),(R Z5966 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z6885 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z381,Z4280,Z381,Z381⟩,⟨(R u32 Z1414 32),(R Z5217 u22 22),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6196 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3209 u94 94),(R Z7234 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4600,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1784,Z5408,Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z6420,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R (R Z7384 u16 16) u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7710,(R u65 Z63 65)⟩,⟨Z1006,Z4847,Z1006,Z1006⟩,⟨Z2046,Z5682,Z2046,Z2046⟩,⟨Z2801,(R Z6730 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R Z271 u22 22),(R Z4154 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1290,(R Z5134 u78 78),Z1290,Z1290⟩,⟨(R u43 Z2243 43),Z6010,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2990,Z6966,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z434 65),(R Z4340 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 (R u30 Z1535 30) 32),Z5252,(R u32 (R u30 Z1535 30) 32),(R u32 (R u30 Z1535 30) 32)⟩,⟨(R Z2483 u108 108),(R Z6250 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3261,(R Z7293 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z773,Z4686,Z773,Z773⟩,⟨(R Z1863 u40 40),(R Z5447 u22 22),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2650 u60 60),(R Z6474 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3545,(R Z7429 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7763 u92 92),(R u65 Z116 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4903,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2089,Z5703,Z2089,Z2089⟩,⟨(R u87 Z2833 87),(R Z6777 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z302,Z4189,Z302,Z302⟩,⟨(R u30 Z1324 30),(R Z5172 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 Z2316 109),(R Z6062 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3080 124),(R Z7030 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4440,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1617,Z5303,Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z6310 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3322,(R (R Z7320 u16 16) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4752 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5487 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,Z6514,Z2677,Z2677⟩,⟨Z3617,(R Z7488 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7638 u88 88),(R u1 Z12 1)⟩,⟨(R Z959 u23 23),Z4783,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1980,Z5594,Z1980,Z1980⟩,⟨(R Z2757 u22 22),(R Z6630 u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z177,(R Z3978 u78 78),Z177,Z177⟩,⟨(R u87 Z1186 87),(R Z5083 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,Z5855,Z2176,Z2176⟩,⟨Z2880,(R Z6840 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z348,Z4236,Z348,Z348⟩,⟨Z1385,Z5201,Z1385,Z1385⟩,⟨(R u45 Z2337 45),Z6154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7186 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z596 76),Z4496,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1755,Z5361,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6382,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,(R (R (R Z7356 u16 16) u40 40) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7674 u40 40) u88 88),(R u65 Z34 65)⟩,⟨Z994,Z4826,Z994,Z994⟩,⟨Z2012,Z5643,Z2012,Z2012⟩,⟨Z2779,Z6678,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z225 65),(R Z4122 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1220,(R Z5119 u78 78),Z1220,Z1220⟩,⟨(R u43 Z2224 43),Z5976,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2973 124),(R Z6905 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z388,Z4296,Z388,Z388⟩,⟨(R u93 Z1503 93),Z5235,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6214,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7242 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z724,Z4626,Z724,Z724⟩,⟨(R u107 Z1818 107),Z5417,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,(R Z7389 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R Z7732 u64 64),(R u65 Z67 65)⟩,⟨Z1018,Z4881,Z1018,Z1018⟩,⟨Z2077,Z5687,Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R Z6747 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z277,(R Z4162 u78 78),Z277,Z277⟩,⟨Z1304,(R Z5158 u78 78),Z1304,Z1304⟩,⟨(R u45 Z2300 45),Z6018,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R Z6980 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4350 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1578 32),Z5257,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2491 49),(R Z6264 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3292,(R (R Z7297 u16 16) u92 92),Z3292,Z3292⟩⟩,⟨⟨(R u76 Z808 76),Z4696,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1870,(R Z5452 u22 22),Z1870,Z1870⟩,⟨Z2660,(R Z6482 u88 88),Z2660,Z2660⟩,⟨Z3553,(R Z7438 u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7804 u40 40),(R u65 Z126 65)⟩,⟨(R u87 Z1072 87),(R Z5061 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2093,Z5794,Z2093,Z2093⟩,⟨Z2844,(R Z6783 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z318,(R Z4194 u22 22),Z318,Z318⟩,⟨Z1341,(R Z5177 u78 78),Z1341,Z1341⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7062 u16 16) u40 40),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4452,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 Z1630 32),Z5309,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2517 113),(R Z6326 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R Z7327 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z907,(R Z4759 u78 78),Z907,Z907⟩,⟨(R u109 Z1930 109),(R Z5493 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2692 49),(R Z6542 u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3633,(R (R Z7511 u64 64) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R (R (R Z7646 u40 40) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u87 Z969 87),Z4795,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1985,Z5623,Z1985,Z1985⟩,⟨Z2762,Z6646,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z181 76),Z3984,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1190 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2200,Z5862,Z2200,Z2200⟩,⟨(R Z2890 u88 88),(R Z6844 u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z359,Z4245,Z359,Z359⟩,⟨Z1400,Z5206,Z1400,Z1400⟩,⟨(R u109 Z2357 109),(R Z6170 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3185,Z7194,Z3185,Z3185⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4500,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1771,Z5391,Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z6390,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3420,(R (R Z7360 u16 16) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7678 u88 88),(R u1 Z39 1)⟩,⟨Z998,Z4832,Z998,Z998⟩,⟨(R Z2021 u40 40),Z5649,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2783,Z6694,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4129 u22 22) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1275 u29 29),(R Z5123 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2234 107),Z5986,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2979,(R (R Z6922 u16 16) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z397,Z4307,Z397,Z397⟩,⟨(R (R u93 Z1513 93) u94 94),Z5241,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6222,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3238,(R (R Z7256 u64 64) u92 92),Z3238,Z3238⟩⟩,⟨⟨(R Z749 u16 16),Z4648,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R Z5436 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R (R Z7396 u16 16) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R (R Z7748 u40 40) u92 92),(R u65 Z71 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4890,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2081,Z5692,Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R Z6765 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z289,(R Z4170 u78 78),Z289,Z289⟩,⟨(R u30 Z1312 30),(R Z5163 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 Z2308 45),(R Z6026 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6996 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z477,(R Z4364 u22 22),Z477,Z477⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5290,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u49 Z2505 49),(R Z6282 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3298,(R (R Z7306 u16 16) u64 64),Z3298,Z3298⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4708,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1879,(R Z5476 u22 22),Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z6490 u64 64) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3572,(R (R Z7447 u40 40) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7831 u64 64),Z139⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5067 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2097,Z5821,Z2097,Z2097⟩,⟨(R Z2863 u40 40),(R Z6796 u92 92),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z330,Z4202,Z330,Z330⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5182 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),Z6102,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R Z7111 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z531 43),Z4462,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5319 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6334,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,(R (R Z7335 u16 16) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z922,(R Z4763 u78 78),Z922,Z922⟩,⟨Z1943,(R Z5498 u22 22),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z6552 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3641,(R (R Z7530 u64 64) u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R u87 Z981 87),(R Z4801 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1989,Z5628,Z1989,Z1989⟩,⟨Z2770,(R Z6658 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z186,Z4003,Z186,Z186⟩,⟨(R u87 Z1194 87),(R (R Z5095 u22 22) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2204 u108 108),Z5871,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2924 113),Z6864,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4252,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1409 u92 92),(R Z5213 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2363 109),(R Z6186 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,(R Z7227 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u45 Z622 45),Z4508,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1779,Z5401,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z6402 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,(R (R Z7376 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R (R Z7686 u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z1002,Z4837,Z1002,Z1002⟩,⟨Z2032,Z5676,Z2032,Z2032⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z262,(R Z4138 u78 78),Z262,Z262⟩,⟨Z1283,(R Z5130 u78 78),Z1283,Z1283⟩,⟨(R u107 Z2238 107),Z6000,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2986 124),(R Z6929 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4320 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5246,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2476,(R Z6238 u16 16),Z2476,Z2476⟩,⟨Z3246,Z7283,Z3246,Z3246⟩⟩,⟨⟨Z753,Z4672,Z753,Z753⟩,⟨(R Z1858 u40 40),(R Z5441 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2628,(R Z6466 u88 88),Z2628,Z2628⟩,⟨Z3521,Z7406,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R (R Z7757 u40 40) u92 92),(R u1 Z91 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4896,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2085,Z5697,Z2085,Z2085⟩,⟨(R u87 Z2829 87),(R (R Z6773 u16 16) u40 40),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4182 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1318 30),(R Z5167 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 Z2312 45),Z6044,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R Z7016 u40 40),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z485 u12 12),Z4422,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5298,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2509 113),Z6294,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u124 Z3307 124),(R Z7315 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1887 u108 108),(R Z5481 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2671 124),Z6502,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3598,Z7466,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R Z7837 u40 40),(R Z162 u12 12)⟩,⟨Z1140,(R Z5072 u78 78),Z1140,Z1140⟩,⟨Z2101,Z5827,Z2101,Z2101⟩,⟨Z2867,Z6813,Z2867,Z2867⟩⟩,⟨⟨(R u87 Z336 87),Z4208,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1360,(R Z5188 u78 78),Z1360,Z1360⟩,⟨Z2329,Z6116,Z2329,Z2329⟩,⟨(R u109 Z3134 109),(R Z7160 u40 40),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4468,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1731,(R Z5325 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6352,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,(R (R Z7339 u16 16) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z927,Z4768,Z927,Z927⟩,⟨(R Z1966 u40 40),(R Z5504 u22 22),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6562 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3658,(R (R Z7572 u40 40) u88 88),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R Z7617 u64 64),(R u1 Z5 1)⟩,⟨Z936,Z4779,Z936,Z936⟩,⟨Z1975,Z5591,Z1975,Z1975⟩,⟨Z2746,(R Z6608 u40 40),Z2746,Z2746⟩⟩,⟨⟨Z174,Z3926,(R Z7847 u64 64),Z174⟩,⟨(R Z1146 u94 94),(R Z5080 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5845,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,(R Z6825 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z344,Z4232,Z344,Z344⟩,⟨Z1381,Z5196,Z1381,Z1381⟩,⟨(R u45 Z2334 45),Z6142,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),(R (R Z7178 u16 16) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4490,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1748,Z5357,Z1748,Z1748⟩,⟨(R u49 Z2531 49),Z6374,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3392,(R Z7351 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7668 u88 88),(R u65 Z30 65)⟩,⟨Z991,(R Z4809 u22 22),Z991,Z991⟩,⟨Z1994,Z5638,Z1994,Z1994⟩,⟨Z2776,(R (R Z6672 u40 40) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z200 1),Z4036,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5101 u22 22) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2221 43),Z5970,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2963,(R Z6895 u40 40),Z2963,Z2963⟩⟩,⟨⟨Z383,Z4284,Z383,Z383⟩,⟨(R u32 Z1418 32),(R Z5218 u22 22),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6206,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3210 u94 94),(R Z7235 u88 88),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4608,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u43 Z1789 43),Z5410,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z6424,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3467,(R (R Z7385 u16 16) u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,Z7723,(R u65 Z64 65)⟩,⟨Z1007,Z4848,Z1007,Z1007⟩,⟨Z2047,Z5683,Z2047,Z2047⟩,⟨Z2804,(R Z6732 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z272 u22 22),(R Z4156 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u93 Z1292 93),(R Z5136 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2244 43),Z6012,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2991,(R (R Z6972 u88 88) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1538 30),Z5253,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R Z2484 u108 108),(R (R Z6254 u16 16) u92 92),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3262,(R Z7294 u16 16),Z3262,Z3262⟩⟩,⟨⟨Z774,Z4688,Z774,Z774⟩,⟨Z1866,(R Z5448 u22 22),Z1866,Z1866⟩,⟨Z2651,(R Z6476 u88 88),Z2651,Z2651⟩,⟨Z3546,(R (R Z7433 u64 64) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R (R Z7765 u64 64) u92 92),(R u65 Z117 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5057 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2090,Z5704,Z2090,Z2090⟩,⟨Z2834,(R (R Z6778 u16 16) u64 64),Z2834,Z2834⟩⟩,⟨⟨Z305,Z4191,Z305,Z305⟩,⟨(R u30 Z1325 30),(R Z5173 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 Z2317 109),(R Z6064 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3083 124),(R (R Z7056 u16 16) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4444,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u87 Z1618 87),Z5305,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2514 113),(R Z6312 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R (R Z7322 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4753 u22 22) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1918 109),(R Z5489 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6518,Z2681,Z2681⟩,⟨Z3618,(R (R Z7502 u88 88) u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R Z7639 u88 88),(R u1 Z18 1)⟩,⟨(R Z962 u23 23),(R Z4784 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1981,Z5596,Z1981,Z1981⟩,⟨(R Z2758 u22 22),Z6638,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u76 Z178 76),(R Z3980 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u87 Z1187 87),(R Z5084 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨Z2883,(R Z6841 u92 92),Z2883,Z2883⟩⟩,⟨⟨Z353,Z4237,Z353,Z353⟩,⟨Z1386,Z5202,Z1386,Z1386⟩,⟨(R u45 Z2338 45),Z6156,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R (R Z7187 u16 16) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z602 76),Z4497,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1756,Z5362,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6384,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,(R (R Z7357 u16 16) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7675 u40 40) u88 88),Z35⟩,⟨Z995,Z4829,Z995,Z995⟩,⟨(R Z2017 u40 40),Z5645,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2780,Z6680,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1221 32),(R Z5120 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u43 Z2225 43),Z5980,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2975 124),(R Z6918 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z390,Z4300,Z390,Z390⟩,⟨(R u93 Z1504 93),Z5238,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6216,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7247 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4628,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5431 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R (R Z7391 u16 16) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R (R Z7742 u40 40) u92 92),(R u65 Z68 65)⟩,⟨Z1019,Z4883,Z1019,Z1019⟩,⟨Z2078,Z5688,Z2078,Z2078⟩,⟨Z2818,(R Z6754 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z283,(R Z4164 u78 78),Z283,Z283⟩,⟨Z1307,(R Z5159 u78 78),Z1307,Z1307⟩,⟨(R u45 Z2301 45),Z6020,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),(R (R Z6981 u64 64) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z455,(R Z4352 u22 22),Z455,Z455⟩,⟨(R u32 Z1579 32),Z5283,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2492 49),(R Z6266 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3293,(R (R Z7301 u16 16) u40 40),Z3293,Z3293⟩⟩,⟨⟨(R u76 Z810 76),Z4702,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1873,(R Z5453 u22 22),Z1873,Z1873⟩,⟨Z2661,(R Z6484 u88 88),Z2661,Z2661⟩,⟨Z3555,Z7442,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R Z7807 u40 40) u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z5064 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2094,Z5805,Z2094,Z2094⟩,⟨Z2847,Z6788,Z2847,Z2847⟩⟩,⟨⟨(R Z323 u23 23),(R Z4195 u22 22),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1342,(R Z5178 u78 78),Z1342,Z1342⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7065 u16 16),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u32 (R u30 Z1636 30) 32),Z5312,(R u32 (R u30 Z1636 30) 32),(R u32 (R u30 Z1636 30) 32)⟩,⟨(R u113 Z2518 113),(R Z6328 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R (R Z7331 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z908 u22 22),(R Z4760 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 Z1931 109),(R Z5494 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R Z6546 u40 40) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3635,(R Z7523 u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R (R Z7647 u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z970,Z4797,Z970,Z970⟩,⟨Z1986,Z5624,Z1986,Z1986⟩,⟨Z2764,Z6648,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z182 76),(R Z3992 u22 22),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1191 87),(R (R Z5090 u22 22) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2201,Z5864,Z2201,Z2201⟩,⟨(R Z2891 u88 88),(R Z6845 u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z365,Z4246,Z365,Z365⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨(R u109 Z2358 109),Z6174,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3186,(R Z7196 u40 40),Z3186,Z3186⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4505,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1772,Z5392,Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z6392,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R Z7680 u88 88),(R u1 Z40 1)⟩,⟨Z999,Z4833,Z999,Z999⟩,⟨Z2022,Z5652,Z2022,Z2022⟩,⟨Z2784,Z6696,Z2784,Z2784⟩⟩,⟨⟨Z244,(R (R Z4130 u22 22) u78 78),Z244,Z244⟩,⟨(R Z1276 u29 29),(R Z5125 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2235 107),(R Z5990 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2983 124),(R (R Z6926 u16 16) u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4308,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5242,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6230 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3239,(R Z7278 u40 40),Z3239,Z3239⟩⟩,⟨⟨Z750,Z4652,Z750,Z750⟩,⟨Z1837,(R Z5437 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R Z7399 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3828,(R (R Z7753 u64 64) u92 92),Z87⟩,⟨(R (R Z1037 u88 88) u92 92),Z4892,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2082,Z5693,Z2082,Z2082⟩,⟨(R u87 Z2823 87),(R Z6766 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z292,(R Z4172 u78 78),Z292,Z292⟩,⟨(R u30 Z1313 30),(R Z5164 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u45 Z2309 45),Z6032,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7000 u64 64) u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z478,(R Z4366 u22 22),Z478,Z478⟩,⟨(R u93 Z1610 93),Z5292,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2506 113),(R Z6284 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3301 124),(R (R Z7308 u16 16) u88 88),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4714,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R Z5477 u22 22),Z1882,Z1882⟩,⟨Z2666,(R (R Z6492 u64 64) u88 88),Z2666,Z2666⟩,⟨Z3575,(R Z7448 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7833 u40 40),Z141⟩,⟨Z1127,(R Z5068 u78 78),Z1127,Z1127⟩,⟨Z2098,Z5823,Z2098,Z2098⟩,⟨(R (R Z2864 u40 40) u64 64),Z6801,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z332 87),Z4203,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5183 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2326 109),(R Z6105 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),(R (R Z7112 u40 40) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4463,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5320 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6338,Z2522,Z2522⟩,⟨Z3373,(R (R Z7336 u16 16) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z923,(R Z4764 u78 78),Z923,Z923⟩,⟨Z1962,(R Z5499 u22 22),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z6554 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3652,(R Z7551 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R Z7660 u88 88),(R u65 Z26 65)⟩,⟨Z982,(R Z4805 u22 22),Z982,Z982⟩,⟨Z1990,Z5630,Z1990,Z1990⟩,⟨Z2771,(R Z6662 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z187 76),Z4004,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5096 u22 22) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R Z2205 u108 108),Z5960,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z6873 u40 40) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4254 u22 22),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1410 u92 92),(R Z5214 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2381 u78 78),(R Z6188 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3206 u94 94),(R (R Z7228 u88 88) u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u109 Z657 109),Z4510,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1780,Z5403,Z1780,Z1780⟩,⟨Z2574,(R Z6404 u88 88),Z2574,Z2574⟩,⟨Z3462,(R (R Z7377 u16 16) u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R (R Z7687 u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z1003,Z4843,Z1003,Z1003⟩,⟨Z2038,Z5678,Z2038,Z2038⟩,⟨Z2789,(R Z6715 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z265,(R Z4140 u78 78),Z265,Z265⟩,⟨Z1284,(R Z5131 u78 78),Z1284,Z1284⟩,⟨(R u107 Z2239 107),Z6002,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2987 124),(R Z6930 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4322 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1518 93),Z5249,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2477,(R Z6240 u16 16),Z2477,Z2477⟩,⟨Z3248,Z7284,Z3248,Z3248⟩⟩,⟨⟨Z758,Z4674,Z758,Z758⟩,⟨(R Z1859 u40 40),(R Z5442 u22 22),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2638,(R Z6468 u88 88),Z2638,Z2638⟩,⟨Z3522,(R Z7410 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R (R (R Z7758 u40 40) u64 64) u92 92),(R u1 Z99 1)⟩,⟨Z1042,Z4897,Z1042,Z1042⟩,⟨Z2086,Z5698,Z2086,Z2086⟩,⟨Z2830,(R Z6774 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z298 u78 78),(R Z4184 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1319 30),(R Z5168 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),Z7017,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u76 Z488 76),Z4423,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1614 93),Z5299,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2510 113),Z6296,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3314 u96 96),(R Z7316 u16 16),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4730,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1888 u108 108),(R Z5482 u22 22),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2672 124),Z6506,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3602,(R Z7474 u40 40),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,(R (R Z7839 u40 40) u64 64),(R Z163 u12 12)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5073 u22 22) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5828,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2868,(R (R Z6819 u88 88) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z340 87),Z4220,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1362,(R Z5189 u78 78),Z1362,Z1362⟩,⟨(R u45 Z2330 45),(R Z6124 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3137 109),(R (R Z7162 u40 40) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4480,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1742,(R Z5326 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z6356 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,(R (R Z7340 u16 16) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z930,(R Z4769 u22 22),Z930,Z930⟩,⟨(R Z1967 u40 40),(R Z5505 u22 22),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2720 113),(R Z6564 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3671,(R Z7573 u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R (R Z7622 u40 40) u64 64),(R u1 Z8 1)⟩,⟨(R Z957 u23 23),Z4780,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1976,Z5592,Z1976,Z1976⟩,⟨Z2748,Z6620,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z175 76),Z3942,(R Z7850 u64 64),(R u76 Z175 76)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5081 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2155,Z5852,Z2155,Z2155⟩,⟨Z2877,(R Z6827 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z345 87),Z4233,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1382,Z5199,Z1382,Z1382⟩,⟨(R u45 Z2335 45),(R Z6148 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7182 u16 16) u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z592 76),Z4492,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1749,Z5358,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z6378 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3394,(R (R Z7354 u16 16) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7672 u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z992,(R Z4811 u22 22),Z992,Z992⟩,⟨Z1995,Z5641,Z1995,Z1995⟩,⟨Z2777,Z6674,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z206 1),Z4044,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1218 32),(R Z5115 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u43 Z2222 43),Z5972,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2965,Z6896,Z2965,Z2965⟩⟩,⟨⟨Z384,Z4292,Z384,Z384⟩,⟨(R u32 Z1424 32),(R Z5220 u22 22),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6208,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3211,(R Z7238 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u30 Z688 30),Z4616,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u43 Z1801 43),Z5411,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),(R Z6428 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,Z7724,(R u65 Z65 65)⟩,⟨Z1008,Z4870,Z1008,Z1008⟩,⟨Z2048,Z5685,Z2048,Z2048⟩,⟨Z2815,(R Z6738 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R Z273 u22 22),(R Z4158 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u93 Z1293 93),(R Z5137 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2247 43),Z6014,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2997,(R Z6975 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R Z4346 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R (R Z1544 u22 22) u29 29) 30),Z5254,(R u30 (R (R Z1544 u22 22) u29 29) 30),(R u30 (R (R Z1544 u22 22) u29 29) 30)⟩,⟨(R Z2486 u108 108),(R (R Z6256 u16 16) u92 92),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3263,(R (R Z7295 u16 16) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z775,Z4692,Z775,Z775⟩,⟨Z1867,(R Z5449 u22 22),Z1867,Z1867⟩,⟨(R Z2652 u60 60),(R Z6478 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3547,(R Z7434 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7802 u64 64),(R u65 Z118 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5058 u22 22) u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2091,Z5707,Z2091,Z2091⟩,⟨Z2840,Z6779,Z2840,Z2840⟩⟩,⟨⟨Z309,Z4192,Z309,Z309⟩,⟨(R u30 Z1326 30),(R Z5174 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3089 124),(R Z7057 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4448,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u32 (R u30 Z1626 30) 32),Z5306,(R u32 (R u30 Z1626 30) 32),(R u32 (R u30 Z1626 30) 32)⟩,⟨(R u113 Z2515 113),Z6318,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,(R Z7325 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u22 22),(R Z4755 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u109 Z1924 109),(R Z5490 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z6538 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R (R Z7506 u40 40) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7640 u88 88),(R u65 Z19 65)⟩,⟨(R u87 Z967 87),Z4791,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1982,Z5597,Z1982,Z1982⟩,⟨(R Z2759 u22 22),Z6640,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z179,Z3981,Z179,Z179⟩,⟨(R u87 Z1188 87),(R Z5086 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2178,Z5858,Z2178,Z2178⟩,⟨(R Z2888 u88 88),(R (R Z6842 u40 40) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z354,Z4238,Z354,Z354⟩,⟨Z1397,Z5203,Z1397,Z1397⟩,⟨(R u45 Z2339 45),Z6160,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u30 Z3176 30),Z7191,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4498,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1768,Z5385,Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6386,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3415,(R (R Z7358 u16 16) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R (R Z7676 u40 40) u88 88),(R u1 Z36 1)⟩,⟨Z996,Z4830,Z996,Z996⟩,⟨(R Z2018 u40 40),Z5646,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2781,Z6684,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5121 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 Z2232 107),(R Z5982 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2976 124),(R Z6919 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z392,Z4305,Z392,Z392⟩,⟨(R u93 Z1505 93),Z5239,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2435,Z6218,Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R (R Z7251 u40 40) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4636,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5434 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z6450 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,(R Z7392 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7746 u92 92),(R u65 Z69 65)⟩,⟨Z1025,Z4887,Z1025,Z1025⟩,⟨Z2079,Z5689,Z2079,Z2079⟩,⟨(R u87 Z2820 87),(R Z6763 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z285,(R Z4166 u78 78),Z285,Z285⟩,⟨(R u30 Z1308 30),(R Z5160 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u45 Z2306 45),Z6022,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6993 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z459,(R Z4356 u22 22),Z459,Z459⟩,⟨(R u32 Z1582 32),Z5286,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2495 49),(R (R Z6272 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u124 Z3295 124),(R Z7302 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z812,Z4704,Z812,Z812⟩,⟨Z1875,(R Z5473 u22 22),Z1875,Z1875⟩,⟨(R u124 Z2662 124),(R Z6486 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3557,(R Z7443 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R Z7811 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z5065 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2095,Z5816,Z2095,Z2095⟩,⟨Z2853,(R Z6792 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z328,(R Z4196 u22 22),Z328,Z328⟩,⟨Z1343,(R Z5179 u78 78),Z1343,Z1343⟩,⟨(R u109 Z2323 109),Z6094,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7067 u16 16) u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4456,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),(R Z5314 u22 22),(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,⟨(R u113 Z2519 113),Z6330,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,(R (R Z7332 u16 16) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z920,(R Z4761 u78 78),Z920,Z920⟩,⟨(R u109 Z1936 109),(R Z5495 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2700 49),(R (R Z6548 u40 40) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3637,(R (R Z7525 u40 40) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R (R Z7648 u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R u87 Z979 87),Z4798,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1987,Z5626,Z1987,Z1987⟩,⟨Z2768,(R Z6650 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z184 76),Z4000,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u87 Z1192 87),(R (R Z5093 u22 22) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2202 u108 108),Z5865,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z2892 u88 88),(R Z6846 u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z374 u16 16),Z4248,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1407 u92 92),(R Z5209 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2360 109),Z6178,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,Z7200,Z3195,Z3195⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4506,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1774,Z5395,Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R (R Z7371 u16 16) u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R (R Z7681 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1000,Z4834,Z1000,Z1000⟩,⟨Z2028,Z5674,Z2028,Z2028⟩,⟨Z2785,(R Z6698 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z247,(R (R Z4131 u22 22) u78 78),Z247,Z247⟩,⟨(R Z1279 u29 29),(R Z5126 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2236 107),(R Z5992 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2984 124),(R Z6927 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4312,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5243,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6234 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3241,(R Z7279 u40 40),Z3241,Z3241⟩⟩,⟨⟨Z751,Z4656,Z751,Z751⟩,⟨Z1841,(R Z5438 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z6462 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3517,(R Z7401 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7754 u40 40) u92 92),Z88⟩,⟨(R Z1038 u88 88),Z4893,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨Z2827,(R (R Z6767 u16 16) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R Z294 u78 78),(R Z4174 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1314 30),(R Z5165 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 Z2310 45),Z6034,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R Z7010 u40 40),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4368 u22 22),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1611 93),Z5293,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2507 113),(R Z6286 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3302 124),(R (R Z7310 u16 16) u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4716,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1884 u108 108),(R Z5479 u22 22),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6494 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3578,(R Z7451 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z151,Z3882,(R Z7834 u40 40),Z151⟩,⟨Z1128,(R Z5069 u78 78),Z1128,Z1128⟩,⟨Z2099,Z5824,Z2099,Z2099⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6805 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z334 87),Z4204,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5185 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2327 109),(R Z6108 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R (R Z7117 u64 64) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4464,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5322 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6342,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R (R (R Z7337 u16 16) u40 40) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z924,(R Z4766 u78 78),Z924,Z924⟩,⟨(R Z1964 u40 40),(R Z5501 u22 22),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6558 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3653,(R Z7552 u40 40),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R (R Z7661 u40 40) u88 88),(R u65 Z27 65)⟩,⟨Z986,(R Z4806 u22 22),Z986,Z986⟩,⟨Z1991,Z5631,Z1991,Z1991⟩,⟨Z2773,(R Z6664 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5097 u22 22) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2212 43),Z5962,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z6877 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4256 u22 22),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1411 u92 92),(R Z5215 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6190,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3207 u94 94),(R (R Z7232 u40 40) u88 88),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u109 Z659 109),Z4512,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,Z5404,Z1781,Z1781⟩,⟨Z2575,(R Z6410 u92 92),Z2575,Z2575⟩,⟨Z3463,(R (R Z7382 u16 16) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R Z7695 u92 92),(R u1 Z45 1)⟩,⟨Z1004,Z4844,Z1004,Z1004⟩,⟨Z2043,Z5679,Z2043,Z2043⟩,⟨Z2792,(R Z6721 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R Z268 u22 22),(R Z4142 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u93 Z1286 93),(R Z5132 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2240 107),(R Z6006 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2988 124),(R (R Z6931 u16 16) u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4324 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R u30 Z1531 30) 32),Z5250,(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨Z2481,(R (R Z6246 u16 16) u88 88),Z2481,Z2481⟩,⟨Z3258,Z7287,Z3258,Z3258⟩⟩,⟨⟨Z764,Z4676,Z764,Z764⟩,⟨(R Z1860 u40 40),(R Z5445 u22 22),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2647,(R (R Z6470 u40 40) u88 88),Z2647,Z2647⟩,⟨Z3524,(R (R Z7424 u88 88) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R Z7759 u92 92),(R u1 Z100 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4899,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2087,Z5700,Z2087,Z2087⟩,⟨(R u87 Z2831 87),(R Z6775 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4186 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1320 30),(R Z5170 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 Z2314 109),(R Z6054 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R Z7024 u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z489 76),Z4424,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u87 Z1615 87),Z5301,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2511 113),(R Z6304 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R Z7317 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1889 u108 108),(R Z5483 u22 22),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2673,Z6508,Z2673,Z2673⟩,⟨Z3613,(R Z7477 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R (R Z7841 u40 40) u64 64),Z164⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5075 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5831,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R Z6822 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z341,Z4224,Z341,Z341⟩,⟨Z1363,(R Z5192 u78 78),Z1363,Z1363⟩,⟨(R u45 Z2331 45),Z6126,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3139 109),(R Z7173 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z554 107),Z4481,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1743,Z5347,Z1743,Z1743⟩,⟨(R u49 Z2528 49),Z6358,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3384,(R (R Z7341 u16 16) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z932,Z4771,Z932,Z932⟩,⟨(R Z1969 u40 40),(R Z5508 u22 22),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2731,(R (R Z6566 u64 64) u92 92),Z2731,Z2731⟩,⟨Z3672,(R (R Z7577 u64 64) u88 88),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R (R Z7633 u88 88) u92 92),(R u1 Z9 1)⟩,⟨(R Z958 u23 23),Z4782,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1979,Z5593,Z1979,Z1979⟩,⟨(R Z2756 u22 22),(R Z6626 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u76 Z176 76),Z3966,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1185 87),(R Z5082 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,Z5853,Z2175,Z2175⟩,⟨Z2878,(R (R Z6828 u64 64) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z346 87),Z4234,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1383,Z5200,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z6152,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7183 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4494,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1754,Z5359,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6380 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R (R Z7355 u16 16) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R (R Z7673 u40 40) u88 88),(R u65 Z32 65)⟩,⟨Z993,(R Z4812 u22 22),Z993,Z993⟩,⟨Z1996,Z5642,Z1996,Z1996⟩,⟨Z2778,Z6676,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),(R Z5118 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u43 Z2223 43),Z5974,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2968 u60 60),(R Z6900 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z386,Z4294,Z386,Z386⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5221 u22 22),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6210 u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),Z7240,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),Z5413,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R Z7388 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,Z7727,(R u65 Z66 65)⟩,⟨Z1009,Z4874,Z1009,Z1009⟩,⟨Z2076,Z5686,Z2076,Z2076⟩,⟨Z2816,Z6743,Z2816,Z2816⟩⟩,⟨⟨Z276,(R Z4160 u78 78),Z276,Z276⟩,⟨(R u93 Z1299 93),(R Z5157 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R (R Z6976 u40 40) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),(R Z4348 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,Z5256,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6262 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3291 124),(R Z7296 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z776,Z4694,Z776,Z776⟩,⟨Z1869,(R Z5450 u22 22),Z1869,Z1869⟩,⟨(R u124 Z2659 124),(R Z6480 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3551,Z7436,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R Z7803 u40 40),(R u65 Z125 65)⟩,⟨(R u87 Z1071 87),(R Z5060 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2092,Z5790,Z2092,Z2092⟩,⟨Z2841,(R Z6781 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z315,(R Z4193 u22 22),Z315,Z315⟩,⟨Z1327,(R Z5176 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z6080 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7058 u16 16) u92 92),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z505,Z4450,Z505,Z505⟩,⟨(R u32 (R u30 Z1627 30) 32),Z5308,(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,⟨(R u113 Z2516 113),Z6322,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R (R Z7326 u16 16) u40 40),Z3337,Z3337⟩⟩,⟨⟨(R Z906 u22 22),(R Z4756 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1925 109),(R Z5492 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z6540 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3620,(R Z7507 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R (R Z7644 u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R u87 Z968 87),Z4794,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1984,Z5620,Z1984,Z1984⟩,⟨(R Z2760 u22 22),Z6642,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z180,Z3983,Z180,Z180⟩,⟨(R u87 Z1189 87),(R Z5087 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2180,Z5859,Z2180,Z2180⟩,⟨(R Z2889 u88 88),(R Z6843 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z356,Z4240,Z356,Z356⟩,⟨Z1398,Z5204,Z1398,Z1398⟩,⟨(R u109 Z2356 109),(R Z6166 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),(R Z7192 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4499,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1770,Z5388,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6388,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,(R (R Z7359 u16 16) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R (R (R Z7677 u40 40) u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z997,Z4831,Z997,Z997⟩,⟨(R Z2020 u40 40),Z5648,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2782,Z6690,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),(R Z4128 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z5122 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z5984 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,(R (R Z6920 u16 16) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z394,Z4306,Z394,Z394⟩,⟨(R u93 Z1509 93),Z5240,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6220,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3237,(R Z7255 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4644,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5435 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z6452 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R (R Z7394 u16 16) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R (R Z7747 u64 64) u92 92),(R u65 Z70 65)⟩,⟨Z1031,Z4889,Z1031,Z1031⟩,⟨Z2080,Z5691,Z2080,Z2080⟩,⟨Z2821,(R Z6764 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨Z1310,(R Z5161 u78 78),Z1310,Z1310⟩,⟨(R u45 Z2307 45),Z6024,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z6995 u40 40) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z466,(R Z4362 u22 22),Z466,Z466⟩,⟨Z1591,Z5288,Z1591,Z1591⟩,⟨(R u49 Z2499 49),(R Z6276 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3296 124),(R Z7305 u16 16),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u76 Z821 76),Z4706,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1876,(R Z5475 u22 22),Z1876,Z1876⟩,⟨(R u124 Z2663 124),(R Z6488 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3561,(R Z7445 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R (R Z7822 u40 40) u64 64),(R u65 Z130 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5066 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2096,Z5817,Z2096,Z2096⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6794 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z4201,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1353,(R Z5181 u78 78),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z6097 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7102,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4461,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1678,(R Z5315 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2520 113),Z6332,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3357,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z921,(R Z4762 u78 78),Z921,Z921⟩,⟨Z1939,(R Z5497 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z6550 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3639,(R Z7526 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7649 u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u87 Z980 87),(R Z4800 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1988,Z5627,Z1988,Z1988⟩,⟨Z2769,(R Z6654 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z185 76),Z4001,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u87 Z1193 87),(R (R Z5094 u22 22) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2203 u108 108),Z5868,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u49 Z2902 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4250,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1408 u92 92),(R Z5210 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2361 109),Z6184,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3198,(R Z7201 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4507,Z618,Z618⟩,⟨Z1778,Z5398,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z6398 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R Z7372 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R Z7684 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1001,Z4836,Z1001,Z1001⟩,⟨Z2029,Z5675,Z2029,Z2029⟩,⟨Z2786,(R Z6706 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z258,(R (R Z4132 u22 22) u78 78),Z258,Z258⟩,⟨(R u93 Z1281 93),(R Z5129 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2237 107),Z5998,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2985 124),(R Z6928 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4318 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5245,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2475,(R Z6236 u16 16),Z2475,Z2475⟩,⟨Z3242,(R (R Z7282 u40 40) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z752,Z4668,Z752,Z752⟩,⟨Z1853,(R Z5439 u22 22),Z1853,Z1853⟩,⟨Z2626,(R Z6464 u88 88),Z2626,Z2626⟩,⟨Z3519,(R Z7405 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R Z7755 u40 40) u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4894,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2084,Z5696,Z2084,Z2084⟩,⟨(R u87 Z2828 87),(R (R Z6769 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4176 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R Z5166 u78 78),Z1317,Z1317⟩,⟨(R u45 Z2311 45),(R Z6038 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R Z7015 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z484,Z4421,Z484,Z484⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5296,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2508 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3304,(R (R Z7314 u16 16) u40 40),Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4718,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1885 u108 108),(R Z5480 u22 22),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2669 124),(R Z6496 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3581,(R (R Z7452 u64 64) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z160,Z3883,(R (R Z7836 u40 40) u64 64),Z160⟩,⟨Z1131,(R Z5071 u78 78),Z1131,Z1131⟩,⟨Z2100,Z5826,Z2100,Z2100⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6808 u92 92),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z335,Z4206,Z335,Z335⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5186 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2328 109),Z6110,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3119 45),(R Z7159 u40 40),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4466,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5323 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6346 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,(R (R Z7338 u16 16) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z4767 u78 78),Z926,Z926⟩,⟨(R Z1965 u40 40),(R Z5502 u22 22),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2718 113),(R Z6560 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3654,(R (R Z7568 u88 88) u92 92),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7666 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z989,(R Z4807 u22 22),Z989,Z989⟩,⟨Z1992,Z5633,Z1992,Z1992⟩,⟨Z2774,(R Z6666 u40 40),Z2774,Z2774⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5098 u22 22) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2213 43),Z5964,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z6883 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z380,Z4268,Z380,Z380⟩,⟨Z1412,(R Z5216 u22 22),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6194 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3208 u94 94),(R Z7233 u88 88),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4592,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1782,Z5406,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z6412 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3464,(R (R Z7383 u16 16) u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R Z7696 u64 64) u92 92),(R u65 Z62 65)⟩,⟨Z1005,Z4845,Z1005,Z1005⟩,⟨Z2044,Z5681,Z2044,Z2044⟩,⟨Z2795,Z6726,Z2795,Z2795⟩⟩,⟨⟨(R Z270 u22 22),(R Z4144 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1287 93),(R Z5133 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6008 u40 40),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2989,(R Z6965 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),(R Z4338 u22 22),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 (R u30 Z1532 30) 32),Z5251,(R u32 (R u30 Z1532 30) 32),(R u32 (R u30 Z1532 30) 32)⟩,⟨(R Z2482 u108 108),(R (R Z6248 u16 16) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3260,(R Z7291 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z772,Z4680,Z772,Z772⟩,⟨(R Z1862 u40 40),(R Z5446 u22 22),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2649 u60 60),(R (R Z6472 u40 40) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3525,(R (R Z7428 u40 40) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R Z7760 u92 92),(R u65 Z115 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4900,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2088,Z5701,Z2088,Z2088⟩,⟨(R u87 Z2832 87),(R Z6776 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨Z1323,(R Z5171 u78 78),Z1323,Z1323⟩,⟨(R u109 Z2315 109),(R Z6056 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3079 124),(R (R Z7026 u40 40) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z495,Z4437,Z495,Z495⟩,⟨(R u87 Z1616 87),Z5302,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2512 113),Z6306,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R (R Z7319 u16 16) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R Z5486 u22 22),Z1890,Z1890⟩,⟨(R u124 Z2674 124),(R Z6510 u40 40),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3614,(R (R Z7478 u40 40) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3902 u78 78),(R (R Z7842 u40 40) u64 64),(R u76 Z172 76)⟩,⟨(R Z1144 u88 88),(R Z5076 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5837,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2871,(R (R Z6823 u40 40) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z342 87),Z4228,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1365,(R Z5193 u22 22),Z1365,Z1365⟩,⟨(R u45 Z2332 45),(R Z6130 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7176 u16 16) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4484,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1744,Z5350,Z1744,Z1744⟩,⟨(R u49 Z2529 49),(R Z6362 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,(R (R (R Z7342 u16 16) u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z933,Z4772,Z933,Z933⟩,⟨Z1970,Z5589,Z1970,Z1970⟩,⟨Z2734,(R (R Z6568 u64 64) u92 92),Z2734,Z2734⟩,⟨Z3675,(R (R Z7596 u64 64) u92 92),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35636 ok35636)
