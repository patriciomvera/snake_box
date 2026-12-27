import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 57349) (lf 57349)) (node (lf 352291) (lf 864783491727163420) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 1044957720237375526) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 134153170223166) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (node (lf 15771984011) (lf 9371810767442782191646) (lf 15771984011) (lf 15771984011)) (node (lf 121510062301325) (lf 747672308155727880) (lf 121510062301325) (lf 121510062301325)) (lf 139104127590605)) (node (node (lf 10671480967) (lf 10603487262) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025331) (lf 109963242962996) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 107761669537806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056315)) (node (node (lf 10671546503) (lf 17046683715) (lf 10671546503) (lf 10671546503)) (node (lf 4228341791) (lf 123158724870216) (lf 4228341791) (lf 4228341791)) (node (lf 8389402717) (lf 97867541135396) (lf 8389402717) (lf 8389402717)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 900825483422728220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 134154579509296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 17181818990) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (node (lf 12819193999) (lf 6862999535715749363752) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 129751499767816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943823)) (node (node (lf 10035389073414974177288) (lf 1008913530995081268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228325399) (lf 7822284280641524072506) (lf 4228325399) (lf 4228325399)) (node (lf 1728663) (lf 765702107344224292) (lf 1728663) (lf 1728663)) (lf 16846315707)) (node (node (lf 972878685320429704) (lf 6641584550441164013584) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356228145) (lf 138552693194836) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 140748628820006) (lf 778319) (lf 778319)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 1008922871206674460) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 15838576723) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047258153)) (node (node (lf 42333143965709) (lf 918841536031588368) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369129474381381648) (lf 7822284270745919422504) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395977) (lf 140748226920460) (lf 53331750395977) (lf 53331750395977)) (lf 7852679253)) (node (node (lf 936836693155233932) (lf 954868685058244672) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362543145) (lf 139650460008506) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 129753110380592) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131228)) (node (node (lf 1279072873654468628) (lf 102264245534736) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140750441873568) (lf 87970326142988) (lf 140750441873568) (lf 140750441873568)) (node (lf 9445746397716005191888) (lf 129753781469226) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 8264952079822667284510) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 76974940848136) (lf 44535388872717) (lf 44535388872717)) (lf 16040960235)) (node (node (lf 43432789811215) (lf 109962102112284) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 7527109350565335220276) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 104463000387596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 134705544077493)) (node (node (lf 12147925139) (lf 1144026468625399884) (lf 12147925139) (lf 12147925139)) (node (lf 138001528610987) (lf 9298086860234290741312) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 936853186835775550) (lf 1810635) (lf 1810635)) (lf 9445881521099734106334)) (node (node (lf 8191210140627843104910) (lf 123154966773776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 1728672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 140751447654448) (lf 1892547) (lf 1892547)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1144006672784883740) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 116010422517808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733))) (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267627) (lf 112160789856286) (lf 7315267627) (lf 7315267627)) (node (lf 130305886822541) (lf 1153012773199069192) (lf 130305886822541) (lf 130305886822541)) (lf 138554371817676)) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 8265096207105371308084) (lf 101716973625493) (lf 101716973625493)) (node (lf 729171) (lf 17181032462) (lf 729171) (lf 729171)) (lf 8389615675)) (node (node (lf 12416458901) (lf 837748699420655632) (lf 12416458901) (lf 12416458901)) (node (lf 12953575611) (lf 116561923440716) (lf 12953575611) (lf 12953575611)) (node (lf 6241820701) (lf 107763145932836) (lf 6241820701) (lf 6241820701)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 12885426204) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485861384) (lf 14161477688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577798375)) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 7600869298665473605672) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297862) (lf 78074720927756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718415)) (node (node (lf 88520417992845) (lf 1144013272338382900) (lf 88520417992845) (lf 88520417992845)) (node (lf 1396149973103820838) (lf 109963645616186) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2023623) (lf 1044925284241702948) (lf 2023623) (lf 2023623)) (lf 14020088513050675347548)) (node (node (lf 3959660571) (lf 9297915697060171284496) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 139653010145376) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 104464745218086) (lf 1827023) (lf 1827023)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 1144037459110920220) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 15973638254) (lf 1663051) (lf 1663051)) (lf 128108474212521)) (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 112709673787531) (lf 112709673787531)) (node (lf 7718002739) (lf 9371810772940340330536) (lf 7718002739) (lf 7718002739)) (node (lf 12396576851988690042896) (lf 91268860657676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389566517)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (node (lf 12953526441) (lf 109964048269376) (lf 12953526441) (lf 12953526441)) (node (lf 1777865) (lf 1098976176351641650) (lf 1777865) (lf 1777865)) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 7527136352371890192400) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 14161117196) (lf 1630403) (lf 1630403)) (node (lf 9445746397715736690848) (lf 11945787440) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 7084387480700872769566) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 738678308946083848) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846282987)) (node (node (lf 87420906365067) (lf 123156241842204) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 102266661453876) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 129751768203276) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1103514964915290292)) (node (node (lf 14295408773) (lf 14228676692) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 9298113881832055013440) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056415) (lf 140753327358060) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054)) (node (node (lf 12953329823) (lf 9372080975723843518480) (lf 12953329823) (lf 12953329823)) (node (lf 7822338331541218279556) (lf 17181179987) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 134152364916786) (lf 1925283) (lf 1925283)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 12080021532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 1728560) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 130855843250256) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (node (lf 3288637453) (lf 9298113863140357341214) (lf 3288637453) (lf 3288637453)) (node (lf 8707800064226900869260) (lf 1044909887320358920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438324303)) (node (node (lf 26939175854089) (lf 11275624488) (lf 26939175854089) (lf 26939175854089)) (node (lf 828761849185206420) (lf 9298167918430513791028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12617996333166321254422) (lf 93468420816916) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 8255266875)) (node (node (lf 12416458889) (lf 9663905808) (lf 12416458889) (lf 12416458889)) (node (lf 17114341567) (lf 139651667968076) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 130852890460196) (lf 15101305045) (lf 15101305045)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 1135017065582231580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 14161526846) (lf 114912455598217) (lf 114912455598217)) (lf 16040911015)) (node (node (lf 13624270987) (lf 139651063988259) (lf 13624270987) (lf 13624270987)) (node (lf 130854635782310) (lf 9297969753449839362088) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092016033906830) (lf 738678309214519308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577896691)) (node (node (lf 114909770817679) (lf 1008908582051905594) (lf 114909770817679) (lf 114909770817679)) (node (lf 1396149972701069334) (lf 9298086856935755857978) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1777753) (lf 11141382182) (lf 1777753) (lf 1777753)) (lf 1711436585663037532)) (node (node (lf 10671579283) (lf 7379508356586416799760) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744825) (lf 1004393985495842824) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 17181229094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 6862945487022662680606) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 2097363) (lf 15772262603) (lf 15772262603)) (lf 128108541313192)) (node (node (lf 918813498284261508) (lf 89620801110044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602810945683) (lf 113260972589096) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085573321) (lf 9395634188) (lf 123709085573321) (lf 123709085573321)) (lf 68727329169461)) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 7822338327135587500096) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 680011) (lf 12751994942) (lf 680011) (lf 680011)) (lf 1720444884831944766)) (node (node (lf 10551960982613777367054) (lf 9298023783451228373008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412128261) (lf 116008409235476) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 13153894448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 828755251310133384) (lf 9297996769550045495326) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323595) (lf 936836692550746120) (lf 130306155323595) (lf 130306155323595)) (lf 15772246187)) (node (node (lf 9731956871) (lf 138549404860444) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 7527136372163099492404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 8707718963693170966540) (lf 1990867) (lf 1990867)) (lf 17114783975)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 138551351017536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 91270471270436) (lf 1728667) (lf 1728667)) (lf 141304224555201)) (node (node (lf 123708011454623) (lf 864777994168942620) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 14161313828) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 114361557975096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 810740302977712260) (lf 1008908577555300380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933166948361) (lf 122608700391472) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 17181769832) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1351139265060569100) (lf 9371954882630858309662) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1695823) (lf 104462731952136) (lf 1695823) (lf 1695823)) (lf 1648386740300103758)) (node (node (lf 44531361882121) (lf 878307492533633076) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296204436) (lf 9372080995515052818484) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023641) (lf 114359142055956) (lf 2023641) (lf 2023641)) (lf 16980598971)) (node (node (lf 828750302433935496) (lf 8264852992934283558928) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 140200551866527) (lf 138552290541646) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353237) (lf 93469628776486) (lf 16980353237) (lf 16980353237)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1135019264605519900) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 14966882372) (lf 119311039013001) (lf 119311039013001)) (lf 1908841)) (node (node (lf 1155085) (lf 837759150552727568) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 8264979106917989695528) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 855771899526365196) (lf 44535523155985) (lf 44535523155985)) (lf 16846315699)) (node (node (lf 114909770817673) (lf 1135009371618508858) (lf 114909770817673) (lf 114909770817673)) (node (lf 532537) (lf 123157785346106) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 101165807632432) (lf 6510288969) (lf 6510288969)) (lf 141304224719085)) (node (node (lf 12550627467) (lf 9371756716550672252944) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922744) (lf 14161084424) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345474257) (lf 101166478721066) (lf 141302345474257) (lf 141302345474257)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 92369580261406) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1099008065611399276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8255283307)) (node (node (lf 1171471) (lf 102265520603164) (lf 1171471) (lf 1171471)) (node (lf 1089970077883973778) (lf 9298167911833444024360) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912724066449) (lf 1098955282677366796) (lf 114912724066449) (lf 114912724066449)) (lf 134706483601589)) (node (node (lf 10182836931262867980292) (lf 1135017070347386952) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124557991190806554) (lf 9371864829330008408128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007643) (lf 15839002732) (lf 1007643) (lf 1007643)) (lf 141304358953199)) (node (node (lf 88521357582479) (lf 8265060158517142978576) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747322053) (lf 122606553661476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 15972810800) (lf 1876163) (lf 1876163)) (lf 3162411))) (node (node (node (lf 9740205152083120300038) (lf 3285391) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1044936279962452104) (lf 7822284265248361283614) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 738665108900970504) (lf 130305886871693) (lf 130305886871693)) (lf 68726792429645)) (node (node (lf 13892722831) (lf 878300893987373086) (lf 13892722831) (lf 13892722831)) (node (lf 11363716797751741530132) (lf 105565196386356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726248130400632900) (lf 90169483231246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 206715971502136)) (node (node (lf 1237139) (lf 16912769148) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 113263120072776) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 828752495148138532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564759124213952)) (node (node (lf 123708011454609) (lf 1134993975837704220) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302181895) (lf 116009617195046) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 17181376568) (lf 7047258181) (lf 7047258181)) (lf 3359035))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1008898681950502940) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 140752454991910) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 17181425726) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004103) (lf 3375481) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578863022218) (lf 8265042151815214858270) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323533) (lf 6789149491433807593480) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598604)) (node (node (lf 13892706439) (lf 10940039198) (lf 13892706439) (lf 13892706439)) (node (lf 99517816152213) (lf 112162266251316) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 114358739402766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523849851)) (node (node (lf 12416458903) (lf 17047249022) (lf 12416458903) (lf 12416458903)) (node (lf 8523341883) (lf 138551887888456) (lf 8523341883) (lf 8523341883)) (node (lf 6510321693) (lf 101166076067876) (lf 6510321693) (lf 6510321693)) (lf 3260675))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 918839882200645660) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 17181597744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 17181868148) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 16040583339) (lf 7084360464600666636328) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 17180983304) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495)) (node (node (lf 10035389090457605750796) (lf 12080930868) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228276263) (lf 105565599039546) (lf 4228276263) (lf 4228276263)) (node (lf 1827015) (lf 90170691289124) (lf 1827015) (lf 1827015)) (lf 16846250171)) (node (node (lf 972878685320413320) (lf 6862945479326081286160) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1441187619047669808) (lf 139652204838996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 101166210285606) (lf 1040479) (lf 1040479)) (lf 3375377))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 14227767324) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 15839420524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047028777)) (node (node (lf 5167521805) (lf 1008913528579162128) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 90169349013516) (lf 44535388905489) (lf 44535388905489)) (lf 7852679221)) (node (node (lf 936836693155233928) (lf 954870336271843392) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115288703145) (lf 7527172407557188288576) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777877) (lf 17181179952) (lf 1777877) (lf 1777877)) (lf 1153060609606975724)) (node (node (lf 1279072873654468620) (lf 9297996761853464100880) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 565315) (lf 950350790235832332) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 134151828045866) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 98966650126366) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 8559919828922833928200) (lf 59928820162573) (lf 59928820162573)) (lf 16846266603)) (node (node (lf 43432789794827) (lf 112163272884252) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 7600896326860307644468) (lf 31339638579221) (lf 31339638579221)) (node (lf 941365585509941392) (lf 107761535320076) (lf 941365585509941392) (lf 941365585509941392)) (lf 1135041812513980628)) (node (node (lf 14295408787) (lf 13826023502) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 9371873836529263165504) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 1044949473497514064) (lf 2056413) (lf 2056413)) (lf 9445881521099733975230)) (node (node (lf 8191210140627843072142) (lf 9298167898639304491024) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 1826976) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 101167015591986) (lf 1892515) (lf 1892515)) (lf 3195187)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 837768490630152220) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 116010825220144) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 17181474884) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342520453) (lf 3473785) (lf 11342520453) (lf 11342520453)) (node (lf 2885984269) (lf 9371864810638310735902) (lf 2885984269) (lf 2885984269)) (node (lf 130306960629901) (lf 93467615510536) (lf 130306960629901) (lf 130306960629901)) (lf 1135037413930598604)) (node (node (lf 9346855575561) (lf 1135014319085289502) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 729159) (lf 10738630676) (lf 729159) (lf 729159)) (lf 8523833459)) (node (node (lf 14563942549) (lf 864770297587531792) (lf 14563942549) (lf 14563942549)) (node (lf 106115691405471) (lf 123158993305676) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369933) (lf 114360215797796) (lf 8389369933) (lf 8389369933)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 1144019866924613660) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 14966784056) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863)) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 7822230227550390878248) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 7674485122781442850828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144045712696983758)) (node (node (lf 114908697059469) (lf 1144021519816441908) (lf 114908697059469) (lf 114908697059469)) (node (lf 1396149973103820822) (lf 112162668904506) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1630359) (lf 1062939682751217700) (lf 1630359) (lf 1630359)) (lf 1711436586065756268)) (node (node (lf 2080595987) (lf 9371702673355143708688) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047669808) (lf 139654889193596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 114360350015526) (lf 2089183) (lf 2089183)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 16912449564) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 16376291444) (lf 5302231115) (lf 5302231115)) (lf 128108541542600)) (node (node (lf 112709673787525) (lf 1135014318145765392) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 7822320299542938452008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 8560036924712169029644) (lf 114912858317001) (lf 114912858317001)) (lf 7852564565)) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 105565532881064) (lf 9298059838636526469184) (lf 105565532881064) (lf 105565532881064)) (node (lf 761931) (lf 140749435043890) (lf 761931) (lf 761931)) (lf 1153060609204256988)) (node (node (lf 10551960965571011592206) (lf 7600923328666862616592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 14966423564) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 12348489776) (lf 843877) (lf 843877)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 7822257243650597011486) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 87970057420808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819)) (node (node (lf 9731956875) (lf 123158389325852) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 9297996781644673400884) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 130851279847436) (lf 696403) (lf 696403)) (lf 9298262528114529304756)) (node (node (lf 14295670933) (lf 1135023667417153620) (lf 14295670933) (lf 14295670933)) (node (lf 1126004372998078618) (lf 9371900858127027437632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826971) (lf 140753864228980) (lf 1826971) (lf 1826971)) (lf 141304359002337)) (node (node (lf 15100813471) (lf 756691601501437980) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 1004393987374891044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 17181327410) (lf 1990851) (lf 1990851)) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 1144013269854748700) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 778288) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 17181573200) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 7315267621) (lf 9371900839435329765406) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898132620) (lf 140746615554056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438291535)) (node (node (lf 44531361898505) (lf 13087604776) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098979476296319140) (lf 9371954894725486215220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777875) (lf 9932505108) (lf 1777875) (lf 1777875)) (lf 17114833147)) (node (node (lf 14563942537) (lf 6198817656675055681552) (lf 14563942537) (lf 14563942537)) (node (lf 140200686117023) (lf 8265096221399022469198) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 134151425392676) (lf 15101305037) (lf 15101305037)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 954875276826345500) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 14966833214) (lf 128107668906181) (lf 128107668906181)) (lf 16577781927)) (node (node (lf 11476885643) (lf 89619861569552) (lf 11476885643) (lf 11476885643)) (node (lf 130853293572238) (lf 9371756729744811786280) (lf 130853293572238) (lf 130853293572238)) (node (lf 1712209) (lf 765699906978791436) (lf 1712209) (lf 1712209)) (lf 16846332147)) (node (node (lf 88520417976457) (lf 1008913531397734458) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 8265096210403906191418) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 936839992696242214) (lf 6510288981) (lf 6510288981)) (lf 141304224768245)) (node (node (lf 10671579275) (lf 8264952072126085890064) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744801) (lf 116007603929096) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348696) (lf 8707908129171172032550) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 7084306415907579953182) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 2097247) (lf 13758980235) (lf 13758980235)) (lf 128108407095464)) (node (node (lf 112159850864778) (lf 107212987154460) (lf 112159850864778) (lf 112159850864778)) (node (lf 133603213598867) (lf 8265096200508301541416) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858284177) (lf 882782497342357516) (lf 114912858284177) (lf 114912858284177)) (lf 112434676543674628493180980)) (node (node (lf 46731190509587) (lf 1135014321366990912) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909034) (lf 8265060184905422045248) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007699) (lf 13154648132) (lf 1007699) (lf 1007699)) (lf 1720444884026638398)) (node (node (lf 86441664369572064459407374) (lf 9371810759746200797200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 14161182740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 13959299120) (lf 1892581) (lf 1892581)) (lf 3227943))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 9371783745845017919518) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082829) (lf 1044923083607834632) (lf 114912724082829) (lf 114912724082829)) (lf 9224444023324234301610)) (node (node (lf 113809185431687) (lf 138551552344092) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 7600923348458071916596) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 1153035863212032012) (lf 1728659) (lf 1728659)) (lf 139654554599654)) (node (node (lf 188435) (lf 1135030264486920288) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395)) (lf 141304291885280)) (node (node (lf 12953329809) (lf 954849988058529820) (lf 12953329809) (lf 12953329809)) (node (lf 5302198343) (lf 14966620196) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 127555697705016) (lf 1876069) (lf 1876069)) (lf 3424567)))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 1026919682362613922) (lf 12482723868) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57729259970569) (lf 116012436029488) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 130857722298476) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 12819194023) (lf 138549069316126) (lf 12819194023) (lf 12819194023)) (node (lf 61028331806735) (lf 107761266884616) (lf 61028331806735) (lf 61028331806735)) (lf 1648386740300070990)) (node (node (lf 44533509398541) (lf 900827139937992756) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228325427) (lf 7379562422871689527354) (lf 4228325427) (lf 4228325427)) (node (lf 1777815) (lf 129752305074196) (lf 1777815) (lf 1777815)) (lf 17114816755)) (node (node (lf 972865490509791368) (lf 86871082516496) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 17114325151) (lf 139651802185806) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 828753594659766310) (lf 16980353229) (lf 16980353229)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1008919572671741980) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 14161674320) (lf 128107132035209) (lf 128107132035209)) (lf 7047274569)) (node (node (lf 42333143932939) (lf 878304191582781456) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288670225) (lf 102265856147496) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 882793497290637324) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056519836713138)) (node (node (lf 720655664502898824) (lf 900827140743299136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 466985) (lf 9298167921729048674362) (lf 466985) (lf 466985)) (node (lf 794713) (lf 1310768) (lf 794713) (lf 794713)) (lf 141304224719069)) (node (node (lf 837756402512576650) (lf 7084387473004291375120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1153027620231119008) (lf 14966390792) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345474209) (lf 107763548586026) (lf 141302345474209) (lf 141302345474209)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 9297915704756752678942) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 5239505895649074839560) (lf 1679437) (lf 1679437)) (lf 7449960523)) (node (node (lf 17043571204107) (lf 107214866432028) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929061900174174208146) (lf 138549740404776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 97865930522636) (lf 123709085556881) (lf 123709085556881)) (lf 139104664461525)) (node (node (lf 10182981059645083369476) (lf 1144024269602144328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911276715) (lf 7822347334334842257472) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 15973220462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358953151)) (node (node (lf 105014166282383) (lf 112159850332176) (lf 105014166282383) (lf 105014166282383)) (node (lf 112713432342661) (lf 122606687879206) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 16375513136) (lf 1876131) (lf 1876131)) (lf 3457325))) (node (node (node (lf 9740205152083120300036) (lf 3342703) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 10994736881380117200906) (lf 8265006123018195828766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323589) (lf 90169080578056) (lf 130306155323589) (lf 130306155323589)) (lf 8389501005)) (node (node (lf 10671480971) (lf 864780749256523806) (lf 10671480971) (lf 10671480971)) (node (lf 11363716797751741415444) (lf 9298023803242437673012) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762089264516544363790356) (lf 93468018163726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 206715971371064)) (node (node (lf 1302679) (lf 16913031292) (lf 1302679) (lf 1302679)) (node (lf 4362592287) (lf 9371873840927309676616) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 11006246948) (lf 1810525) (lf 1810525)) (lf 141304291655872)) (node (node (lf 1008911880453079184) (lf 1144001175226662940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 122606686961702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 7674701319752812838968) (lf 7047258149) (lf 7047258149)) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 11274616860) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 14161362986) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 114362363281476) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288686629) (lf 109961766567966) (lf 3288686629) (lf 3288686629)) (node (lf 130306960629957) (lf 91268592222216) (lf 130306960629957) (lf 130306960629957)) (lf 138554371817700)) (node (node (lf 13892837519) (lf 10603749406) (lf 13892837519) (lf 13892837519)) (node (lf 134702322573477) (lf 9298077846437966217268) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 127552879132686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389615731)) (node (node (lf 12416376969) (lf 1144052854756982908) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705567) (lf 139651399532616) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 8560118002699601379364) (lf 6241820749) (lf 6241820749)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 2751782919) (lf 954868679756480540) (lf 2751782919) (lf 2751782919)) (node (lf 99135754527523827993837576) (lf 17181696048) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6912794663) (lf 9003074065242245660740) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 7379508369780556333096) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 7674728314962298044424) (lf 131405666967695) (lf 131405666967695)) (lf 17114718439)) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3422871575) (lf 9298023806540972556346) (lf 3422871575) (lf 3422871575)) (node (lf 2023647) (lf 828752502127525924) (lf 2023647) (lf 2023647)) (lf 9372081034555501134010)) (node (node (lf 1269787) (lf 7084306408210998558736) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 9372081013107238862932) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 8560118003799113007142) (lf 778271) (lf 778271)) (lf 3457297))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 15033171996) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 15838576735) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13282128667113555558440)) (node (node (lf 5167620109) (lf 10939924496) (lf 5167620109) (lf 5167620109)) (node (lf 3959857203) (lf 105564391079976) (lf 3959857203) (lf 3959857203)) (node (lf 53331750395921) (lf 747674507178983436) (lf 53331750395921) (lf 53331750395921)) (lf 68727329415253)) (node (node (lf 936836693155217544) (lf 1008911880586788928) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953526453) (lf 7600959383852160712768) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 11946688562) (lf 15101272265) (lf 15101272265)) (lf 1153060609606975708)) (node (node (lf 10478164980977407000588) (lf 9371783738148436525072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 950357387305697292) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 17181261866) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 9297969747952281223198) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 639585917098639368) (lf 59928551661581) (lf 59928551661581)) (lf 15906726091)) (node (node (lf 9961376916589078724614) (lf 116559171977244) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 7822257255745224917044) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322190992) (lf 114358605185036) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1135041812513980596)) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001260109995) (lf 8265096213702441074752) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 1099005863165591656) (lf 1810587) (lf 1810587)) (lf 9445881521099197104318)) (node (node (lf 8191210140077751713934) (lf 138548129792016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311429) (lf 127558315409512) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 104465550524466) (lf 1990891) (lf 1990891)) (lf 3277107)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 864790088797028380) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 122607894986800) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 127557308317776) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3506553) (lf 13490004101) (lf 13490004101)) (node (lf 7315218469) (lf 113260301500446) (lf 7315218469) (lf 7315218469)) (node (lf 8707854109071898132676) (lf 828737101985349640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 138554371768524)) (node (node (lf 26939175854093) (lf 1008898681950502947) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 9371900851529957670964) (lf 134702591025301) (lf 134702591025301)) (node (lf 729111) (lf 936836693356052500) (lf 729111) (lf 729111)) (lf 8523833451)) (node (node (lf 12416360585) (lf 900799095143366672) (lf 12416360585) (lf 12416360585)) (node (lf 140200686117051) (lf 9298167931624653324364) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241755165) (lf 127554355527716) (lf 6241755165) (lf 6241755165)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 127004935774343) (lf 918844280247222300) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 1044957721445335096) (lf 128107132035271) (lf 128107132035271)) (lf 15638257831)) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 8264952085320225423400) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297806) (lf 666609713886167052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1990771)) (node (node (lf 88520417992841) (lf 864793393975787578) (lf 88520417992841) (lf 88520417992841)) (node (lf 1396146674166186006) (lf 9298077849736501100602) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 2023575) (lf 140748495519780) (lf 2023575) (lf 2023575)) (lf 1711436586065756252)) (node (node (lf 2080595979) (lf 6862999522521609830416) (lf 2080595979) (lf 2080595979)) (node (lf 175926222979120) (lf 122606285029384) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826975) (lf 129753513033766) (lf 1826975) (lf 1826975)) (lf 3293461))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 17046683676) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214667) (lf 16376389748) (lf 5302214667) (lf 5302214667)) (lf 128108541542568)) (node (node (lf 79174300680324) (lf 1144003925214478352) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816485367955) (lf 109962437656616) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573325) (lf 93467883945996) (lf 123709085573325) (lf 123709085573325)) (lf 7852564533)) (node (node (lf 12013756563) (lf 12885450816) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9371846814931498893376) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 12349341752) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 10551960982613777399830) (lf 7822284257551779889168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 1098994316951322636) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1044936275599491120) (lf 876645) (lf 876645)) (lf 3309861))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104447385737) (lf 8264979101420431556638) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 828750301493657608) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040943787)) (node (node (lf 113809185431691) (lf 1335324) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 134149814779916) (lf 1745107) (lf 1745107)) (lf 1135041811574325428)) (node (node (lf 117110136283269) (lf 1144030866671910996) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998013082) (lf 123158187999296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 747687701318516772) (lf 1728715) (lf 1728715)) (lf 141304359002305)) (node (node (lf 106113677910161) (lf 810734797835190300) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670170696942895236) (lf 122606552743972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 104465953177656) (lf 1990819) (lf 1990819)) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 864793387331960860) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 1826864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 129757942218856) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315267597) (lf 123155906297886) (lf 7315267597) (lf 7315267597)) (node (lf 8707854107422429315212) (lf 101164197019656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1648386740300103782)) (node (node (lf 44533509398543) (lf 837768497676632116) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098979476296319124) (lf 138550545711156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827033) (lf 97866467393556) (lf 1827033) (lf 1827033)) (lf 16980599027)) (node (node (lf 14564139169) (lf 6641539514444890226704) (lf 14564139169) (lf 14564139169)) (node (lf 12819325087) (lf 116562057658446) (lf 12819325087) (lf 12819325087)) (node (lf 16980386013) (lf 17181212708) (lf 16980386013) (lf 16980386013)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1008918473160097820) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 13154017348) (lf 128106595131529) (lf 128106595131529)) (lf 15503777959)) (node (node (lf 13624500363) (lf 107212047613968) (lf 13624500363) (lf 13624500363)) (node (lf 130854635782286) (lf 7084387486198430908456) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535523156041) (lf 87970325856268) (lf 44535523156041) (lf 44535523156041)) (lf 16443662515)) (node (node (lf 114908697043081) (lf 12483584058) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543157) (lf 116560715481146) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 93469226172458) (lf 5973385289) (lf 5973385289)) (lf 141304224768237)) (node (node (lf 12550660251) (lf 98965710602256) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 122604673695752) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348688) (lf 11408900138) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061833) (lf 7822176178857304195102) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 2097375) (lf 13893197963) (lf 13893197963)) (lf 1925227)) (node (node (lf 112159649513604) (lf 98966985670684) (lf 112159649513604) (lf 112159649513604)) (node (lf 837768498751226002) (lf 116559507521576) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573265) (lf 936825693676109836) (lf 123709085573265) (lf 123709085573265)) (lf 139104664576213)) (node (node (lf 46731190509573) (lf 1144021520621748288) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957909018) (lf 112163071557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 13959954512) (lf 1007691) (lf 1007691)) (lf 141304358985975)) (node (node (lf 88521357615247) (lf 109960827043856) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115941660810297348) (lf 14966489108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 15570108464) (lf 1925349) (lf 1925349)) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 7527136360068471586846) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 140748226887688) (lf 130305886871749) (lf 130305886871749)) (lf 1941613)) (node (node (lf 10671497359) (lf 139648916504604) (lf 10671497359) (lf 10671497359)) (node (lf 11363446580124630417428) (lf 7822284277342989189172) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 10738581518) (lf 1744981) (lf 1744981)) (lf 7852597305)) (node (node (lf 253975) (lf 1144037461594194016) (lf 253975) (lf 253975)) (node (lf 4362592315) (lf 9372081002112122585152) (lf 4362592315) (lf 4362592315)) (node (lf 1663131) (lf 1153012775078117412) (lf 1663131) (lf 1663131)) (lf 141304291885248)) (node (node (lf 15100813457) (lf 1008893184392282140) (lf 15100813457) (lf 15100813457)) (node (lf 6912811079) (lf 1044957720103157796) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 129754720993336) (lf 7315726437) (lf 7315726437)) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 1026913085091496068) (lf 1135009369000722460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 127557509644336) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 134156257230956) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 11476983951) (lf 139648580960286) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 114358336749576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485263)) (node (node (lf 44533509398537) (lf 954870335466537012) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825623079) (lf 7527136375461634375738) (lf 3825623079) (lf 3825623079)) (node (lf 1728711) (lf 134150351650836) (lf 1728711) (lf 1728711)) (lf 17114816747)) (node (node (lf 972878685320429716) (lf 9297870661063897497616) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1144019871287689374) (lf 123159530176596) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1135030266232471756) (lf 11140464678) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061863) (lf 13825064988) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769540) (lf 14966980688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047274537)) (node (node (lf 15944059559941) (lf 864780748316999696) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362477585) (lf 9297996775047603634216) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 936836692819181580) (lf 44535523123217) (lf 44535523123217)) (lf 2007157)) (node (node (lf 7674566190327676371080) (lf 918839888039215168) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362543157) (lf 9371954898024021098554) (lf 4362543157) (lf 4362543157)) (node (lf 729161) (lf 114359947362352) (lf 729161) (lf 729161)) (lf 141304224653533)) (node (node (lf 1279038238836817932) (lf 7527109330774125920272) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140750441922720) (lf 140752454746120) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345441441) (lf 114360618450986) (lf 141302345441441) (lf 141302345441441)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 9371702681051725103134) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 6124949611188743929864) (lf 59928551710733) (lf 59928551710733)) (lf 7449960491)) (node (node (lf 43431850270731) (lf 105564055535644) (lf 43431850270731) (lf 43431850270731)) (node (lf 1089973376418857106) (lf 139649252048936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085524113) (lf 8707664920497642422284) (lf 123709085524113) (lf 123709085524113)) (lf 139104664461493)) (node (node (lf 83418980840616371454885892) (lf 1008918479804039244) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911276699) (lf 8265069192104676802624) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827037) (lf 16375873652) (lf 1827037) (lf 1827037)) (lf 141304358887615)) (node (node (lf 8191075032088930599054) (lf 113259361976336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 14966587440) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 2097200) (lf 1925351) (lf 1925351)) (lf 3178801))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 12550758539) (lf 105563719991326) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 8560027915313891016712) (lf 114912724033677) (lf 114912724033677)) (lf 13429788191944845590604)) (node (node (lf 113810124955787) (lf 878307491057238046) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740197) (lf 9371810779537410097204) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 9529851918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206715166064696)) (node (node (lf 1237127) (lf 17046683683) (lf 1237127) (lf 1237127)) (node (lf 8523358271) (lf 116561655005256) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1044925280483147812) (lf 6510321749) (lf 6510321749)) (lf 141304157438144)) (node (node (lf 303139) (lf 810740295393411100) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 1004403883113906214) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 127556100358206) (lf 7852630117) (lf 7852630117)) (lf 3440955))))) (node (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1134999473395925020) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 14966669354) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3424633) (lf 9731907717) (lf 9731907717)) (node (lf 3288686605) (lf 8265060166213724373022) (lf 3288686605) (lf 3288686605)) (node (lf 121509793800333) (lf 8560036922513145774088) (lf 121509793800333) (lf 121509793800333)) (lf 130307833233612)) (node (node (lf 7600770206283894702214) (lf 13087522846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573461) (lf 113261777895476) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 129751902421006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615723)) (node (node (lf 10805747849) (lf 1144052856904466556) (lf 10805747849) (lf 10805747849)) (node (lf 8523341855) (lf 113263388508236) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 104464611000356) (lf 8389369941) (lf 8389369941)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 1008911876090232860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 14161428530) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040927463)) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 7527082322370501181480) (lf 12819161231) (lf 12819161231)) (node (lf 131405532684431) (lf 639588116121894924) (lf 131405532684431) (lf 131405532684431)) (lf 16040911055)) (node (node (lf 79724190736521) (lf 1135014320561684532) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228177943) (lf 9371810782835944980538) (lf 4228177943) (lf 4228177943)) (node (lf 1826967) (lf 11007164452) (lf 1826967) (lf 1826967)) (lf 2072701)) (node (node (lf 2080612379) (lf 92368640737296) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028280) (lf 138553498501216) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 8707691956389057855526) (lf 1843423) (lf 1843423)) (lf 3522833))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1135030259721961500) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 15839518828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108608430249)) (node (node (lf 81000833945388945089052676) (lf 13087408144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 9298023796645367906344) (lf 3959840787) (lf 3959840787)) (node (lf 53331750363153) (lf 6567788564747913576460) (lf 53331750363153) (lf 53331750363153)) (lf 8389566549)) (node (node (lf 3422724115) (lf 1008913531800387648) (lf 3422724115) (lf 3422724115)) (node (lf 12416622761) (lf 7822320312737077985344) (lf 12416622761) (lf 12416622761)) (node (lf 1843417) (lf 936846589766008882) (lf 1843417) (lf 1843417)) (lf 1153060609606910172)) (node (node (lf 1279072873654419468) (lf 7379562399781945344016) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1614019) (lf 950360685840629772) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 1153035865225297962) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9371756724247253647390) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 78074452492296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726059)) (node (node (lf 9961593089371192508422) (lf 116561319460892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 29140480991253) (lf 8264979113515059462196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322158224) (lf 127552744914956) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1135041812513849524)) (node (node (lf 12147925125) (lf 14228414548) (lf 12147925125) (lf 12147925125)) (node (lf 855786745484361882) (lf 116561118134336) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827019) (lf 140753058922600) (lf 1827019) (lf 1827019)) (lf 9445881518900173848766)) (node (node (lf 10805829777) (lf 139647641436176) (lf 10805829777) (lf 10805829777)) (node (lf 8412670172896167502018) (lf 134151156957267) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 129754318340146) (lf 1925315) (lf 1925315)) (lf 3391797)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 3557105701) (lf 1008905279020367900) (lf 3557105701) (lf 3557105701)) (node (lf 40136939708425) (lf 679984) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 129756331606096) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315218445) (lf 116558836432926) (lf 7315218445) (lf 7315218445)) (node (lf 8117504253868195217548) (lf 9127198728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 44531361898509) (lf 1008898681950724136) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 90169885884436) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 14564139157) (lf 1008885487810871312) (lf 14564139157) (lf 14564139157)) (node (lf 12953575583) (lf 138552156323916) (lf 12953575583) (lf 12953575583)) (node (lf 8389369885) (lf 129753378816036) (lf 8389369885) (lf 8389369885)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 13422362652) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035269) (lf 1062965522885083192) (lf 128107132035269) (lf 128107132035269)) (lf 16040911047)) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 104465014505614) (lf 98967321215016) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125265038) (lf 81373255860236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679219)) (node (node (lf 114908697059465) (lf 878307492936286266) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396149973103722518) (lf 113262180548666) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9076798002143725928598) (lf 91270202916902) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1711436586065690716)) (node (node (lf 3959676955) (lf 7084360451406527102992) (lf 3959676955) (lf 3959676955)) (node (lf 106115691389089) (lf 1004392885984198664) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 134151559610406) (lf 1843297) (lf 1843297)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 6641584558137745408030) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 2097235) (lf 13893214411) (lf 13893214411)) (lf 1049465172316979368)) (node (node (lf 918813498284261508) (lf 1144021517400522768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213615283) (lf 112161460944936) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 828739301008605196) (lf 114912858316945) (lf 114912858316945)) (lf 7852433461)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 7600977398250670227520) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 1044936279357980728) (lf 761883) (lf 761883)) (lf 1720444884832075870)) (node (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 14161133582) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 12751192112) (lf 876647) (lf 876647)) (lf 3162407))) (node (node (node (lf 40133315338245) (lf 3228009) (lf 40133315338245) (lf 40133315338245)) (node (lf 128105521160329) (lf 102265185058846) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082885) (lf 10738532360) (lf 114912724082885) (lf 114912724082885)) (lf 16846250155)) (node (node (lf 87420906365063) (lf 1597468) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 7379562419573154644020) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 17181016076) (lf 1728707) (lf 1728707)) (lf 17114783987)) (node (node (lf 954862087049461892) (lf 15033720928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 9371954901322555981888) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403)) (lf 141304358772929)) (node (node (lf 123705863954577) (lf 837756396002066460) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172895966150788) (lf 1004403882979688484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 107764488110136) (lf 1597603) (lf 1597603)) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 954865381221548060) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 116011630624816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 134155988795496) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490266249) (lf 3391869) (lf 13490266249) (lf 13490266249)) (node (lf 7315169293) (lf 9298167906335885885470) (lf 7315169293) (lf 7315169293)) (node (lf 8707854109071898083468) (lf 8560117987306438590472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1648378493627318350)) (node (node (lf 26939175837705) (lf 864790095440904244) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098977826827436180) (lf 139650057355316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 101165002326036) (lf 1777863) (lf 1777863)) (lf 16980599019)) (node (node (lf 14564139145) (lf 6862900443329807499280) (lf 14564139145) (lf 14564139145)) (node (lf 17114325179) (lf 123159127523406) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1153035864822644772) (lf 14832804045) (lf 14832804045)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 13690830876) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 14161576004) (lf 128107668971721) (lf 128107668971721)) (lf 9076870068535266164902)) (node (node (lf 7453250302387237781643) (lf 810737552788455440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130854635749518) (lf 7822257249148155150376) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412365) (lf 10738565132) (lf 53331750412365) (lf 53331750412365)) (lf 16577880243)) (node (node (lf 114909770817677) (lf 13087752250) (lf 114909770817677) (lf 114909770817677)) (node (lf 466997) (lf 9298113878533520130106) (lf 466997) (lf 466997)) (node (lf 729173) (lf 11409817642) (lf 729173) (lf 729173)) (lf 139105067245805)) (node (node (lf 12550627475) (lf 9297969740255699828752) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272032) (lf 1004403881100640264) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457315920) (lf 97867943788586) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 8264898036627138740254) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 140753059438696) (lf 15772246155) (lf 15772246155)) (lf 7449976939)) (node (node (lf 112159850864772) (lf 107214463729692) (lf 112159850864772) (lf 112159850864772)) (node (lf 1089973376486105250) (lf 123156577386536) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 123709085556937) (lf 1044912086343614476) (lf 123709085556937) (lf 123709085556937)) (lf 139104664576181)) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 9298077853035035983936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 15570567272) (lf 614427) (lf 614427)) (lf 141304358985919)) (node (node (lf 105014166282395) (lf 9298059812248247402512) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943859833552900) (lf 1062965520469164052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 15838576688) (lf 1990885) (lf 1990885)) (lf 3326247))) (node (node (node (lf 9740205152082650513412) (lf 3162479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962468488) (lf 7600923336363444011038) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 6125057697579801018376) (lf 112713566560397) (lf 112713566560397)) (lf 68726792478797)) (node (node (lf 113810124972175) (lf 139651063988252) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716797751741530148) (lf 8265006135112823734324) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 64327135043605) (lf 1098966279539032078) (lf 64327135043605) (lf 64327135043605)) (lf 206715971502168)) (node (node (lf 188423) (lf 1144037463741677664) (lf 188423) (lf 188423)) (node (lf 35738356244511) (lf 112163608428616) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 93469494558756) (lf 2056347) (lf 2056347)) (lf 1157564759124213952)) (node (node (lf 15101075617) (lf 10603446300) (lf 15101075617) (lf 15101075617)) (node (lf 6912860231) (lf 140752454975524) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 134152767569976) (lf 7852597349) (lf 7852597349)) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1144016568389681180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 127558314950704) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 17181802604) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 16040419495) (lf 9372080983420424912926) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 127552476479496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718443)) (node (node (lf 10035244958226898321416) (lf 1008905283517022260) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228325415) (lf 7600923351756606799930) (lf 4228325415) (lf 4228325415)) (node (lf 2023635) (lf 1153035863748902932) (lf 2023635) (lf 2023635)) (lf 17114816699)) (node (node (lf 972878684649324680) (lf 9371657637358869921808) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581121) (lf 9298167936022699835476) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1044926379994775590) (lf 794719) (lf 794719)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1135020364117164060) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 15570985064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047258185)) (node (node (lf 1946296333) (lf 878307490117713936) (lf 1946296333) (lf 1946296333)) (node (lf 35737416572945) (lf 9371783751342576058408) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412305) (lf 1062937482385784844) (lf 53331750412305) (lf 53331750412305)) (lf 8389566579)) (node (node (lf 936828446616682632) (lf 918841539252813888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825639465) (lf 138550948364346) (lf 3825639465) (lf 3825639465)) (node (lf 15101272277) (lf 127554087092272) (lf 15101272277) (lf 15101272277)) (lf 139104664527069)) (node (node (lf 10478164980977407000588) (lf 8264979093723850162192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231119008) (lf 950340894631034892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345375905) (lf 127554758180906) (lf 141302345375905) (lf 141302345375905)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 7822230222052832739358) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 630578717843881992) (lf 59928820162629) (lf 59928820162629)) (lf 7181262891)) (node (node (lf 17043571204103) (lf 107215269134364) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 101164465455116) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 139104664330421)) (node (node (lf 10182981059645553156100) (lf 13691805772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105015911211163) (lf 113262583201856) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 2097312) (lf 1810643) (lf 1810643)) (lf 140204310388927)) (node (node (lf 8191210140627843104918) (lf 116557896908816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 1310803) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1062963868517138480) (lf 1990887) (lf 1990887)) (lf 3244337))) (node (node (node (lf 92918464454791) (lf 3309941) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 9298023791147809767454) (lf 15772115115) (lf 15772115115)) (node (lf 130306960662733) (lf 1153011673687425032) (lf 130306960662733) (lf 130306960662733)) (lf 139104127639757)) (node (node (lf 13892706443) (lf 918841536971112478) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 8265042163909842763828) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 936826793187737614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693417238545760312)) (node (node (lf 10671546515) (lf 17046986878) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 9298113886230101524552) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 140748494602276) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 319523) (lf 837761893560287260) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 14161330214) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 129755123646526) (lf 7315693637) (lf 7315693637)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p31030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c12281c5430a053e7635e86fa9f370e5c1b5480f9022203a7ccc8ab106321f44184e2d9c5a155c0e14f978e261d8a7cac6df0b321d127c9c59f1f0a216c42e880d06720e9a7b0c5a5070e3d827c8c0c1197d3e3e1a281989f1b1b2437d4e39866e38e27c5c34507813e261c683bc9f0f0ce476d4f858a76160c2d94f718b463dc27c1c59f0e1e0e0c78a4f8186ea0e6c6a84f7f86ea0e9a786c33906fa168c29d85831e193dee3b88f7a9c7716b41cc8e3a9efb1dac7bdc5950b893de60b585029eef18b43274f759c5600827b9c7031e093dc61c187509edf183c10d4ed19da2228a7b5c5ad1ed53d863818f611c5d3db629c84c70b613dae1c58e3a9e0f22944518f069ed305840104ebb89da3aea3e2c8110f893d9e6a68d5d05de349a7b2c59309b6170a7b1c5770e891fce44487f29e2722947894f6186d23c127afc899112e1cba7aec70f1ea53d6e2ca8f598e321d127abc805101a229442e87bb10b607342a785b29eab3b640e64f5386fa3c067808f069ea316b41ca8e3a9e9f16b47a6c3951d9d3d2e2d5839303be15dc3b14f179e2e1eea7a4c71d0e3617c27a3c4f10e361aea7a2c8a50f7638f27a1c5ab0e3e0e643b44f4181ee12aa79fc4ed0b2e140a79ec4ed0a0513fe1ec84fe9def05d477b4f3b8c121a1279cc0b902753cde27684fe9e6b217442d4ec58cc23b12799c14b05a93c3678685b29e6306a40e04f2f86e60ea2796c5950e893cae3dd88a5100a0ea2794c6270c12193a793c1891bf13c961628dea9e471a7c35285f09dcf13ac7734f218e121cb278fc2c51bc93c761628d449e37167c7188853114a1eec7174f198b463c5278bc8a510a53c4e2d18f129e2b16cc42988a51e27228c3a84f11836603a40ee4f0f858a068a3fbc8110fed3c361d38eed90b6217440648399dda20e2785c8531e1322944514f078b460df43a84ef182ae3bc2782c5a3070e1d42781c27f0be13c0645188a5100a0e9a77fc1af0e123bf62d28175058a0e041aa87fb11321ef40e64efb87fa111277cc899112d3bde2d28377035e073277ac89b107613f2410c83911322082779c72d1cc238c241dc88910753bc62c48eef89d614cc27e8e691c613bb644c88a69dd7168c3818ed5112e226445387509dd30e5c3b14ee789fa20ec44487b303813b9631387609dc71cb42d98e619cc2225a3e1c85d0f853b8644c87b09dbf1bec76ec85b10ba223276dc37b1c7a3b661d38ed78f7622944024ed58e061cb2769c7bb1da322943d74ecf82f638ea22bc1b908ae15e2346c5a70d193b360d981de8f9f165c1ec85008c6b01d43e788910f1d18ce31a86330a5d019e103863500cd3b2e01f80d49d9302a40664ec78c5a3aaa762c6090d0d3b0e33380a90505035e059857881a7034c00380d69d7f082c75f4ec18c2e1b9275fc14b060e3a4a75ec7ab10f21f2a75dc5910a053ae61e1846507ad11de2bc8e2b08ee035275bc20b06021ad416c481990a2206275ac5d70bca1a1a759c0d51d6311e424585789d5f10040104e278416389a756c5410a5d3aae304864c9d5308cc3264ea78c161932033c067046121be440886e9d4b19843424ea3837206dc0104ea187120d9a3cdc8930f353a7e2cd87448eff1dfc0014e9b836e0daa43fc6150d091f8674d82c087df0f1c24483ee8f130f0c30184f707ad1d2e24284750af11b4e44887e082bb1b4c0ae878910fd1d0e3a185630e95018e031852e9d3b0f1c1f74e8d80ce14ba434c2051d191f4e44887ce8f1b189c32647818f021f4a317c5d10f1a21a2253c3c900c6129c31784088ccb198c33285789d371f3c44887dc8fcb081435a86190442002416c47858f0a1f9274cc3c70092186c1f54e978eba1dea3d6c3c70092186c1f647898f121eb23ecc8910fb11f8e3338686892f1f4444987e28923125c2b084909d2b1e7440bc881102d3a4e35a82da9d230814024861b04393a3e33880b50505218e3c088630ba13a3616a82d70012175c110468d8b2214fc2e146898d1217543464e8b914a1eea744c60d0c953a1e30987409d0b14443df888910893a0e35a83050dd13a067418e8113b612d44ee4e8393aa2ddc25c8b789d03130c25e8b869cff013c31082269cfb02d42bc4e7b8d6a182c3714e79875639de44388891011194e3298a849ceb222c412c87d104939ce2d3854509ba170a329c64314b1194632985d30ca131f6120823518f939562d384cd089e12aa219c5a91ca910ae219842b0a5d306660c8c170a5d39c639187210be139be72281e5088f06cc0104441888e145c220466b8cd619a42bc4e6d8a92067a735c549034139a642a8e67913220e2732c583037e16c4731c7b11cc3226442a4e5f889611a272ec4550961396e0fb89f09cb30e541cd8abe9caf0d1c0b5819e899716a41fe844f099612aa72ac3fd095d394e38f87649ca3169c26b85930b81393e38c87489c9b0a941b64e4b990232341228c909c9316940d7870f039e391e3a883698f86217445641a383520d520ccc1a30a3606621b3c3690aee0d9a722c17f03620792721c60b0c95390619e83a69c7f19fc34085f09c7b16940d38e349c7706d40ef4e39858a0caa71bc2c505f138d61bd8e2e9c67066c0ce8091069538c62cf85330afa16ca717c175039938b62bf84c508d138ae05380ab0af138a62f485d5008a0882713c14b05b1) (ReplayFast.packedGroup 6 0x219611f8c7c90bb091c73f48118a86395a3a8c1eb1cb5073e2d281ce8b6f167c2db42cb84060b2a113c1ff044d09ee100827a87a70f0c1e943d587860f521ebc3c307ad127e2d0849e89fb13ac27e44f989d613e22dac59f0b691d3e2d1875083a716940e941cb8b4a072a0e8c5a503a1128e2d1874e89431684251449d8b421272108c5a1094107f60fe82109003204440047ed90221fb22adc85d0ab5207642e881c8f6f21743db479391021e4a424c8931091205644988148f53224c3d447c991261f22430c89310e920ae43e882a8fb721f43ed47a590fa1e92421c8891085211e44488868fd322243f4484591322112414c89910511f9e44c87e69007229442347f9914a1fe21fdc80307f52146401887a909f200c439481b9006206a41ac85110691e8642887a08f2b21443ca47ab90f21eaa3bfc8910efd213644888768f3f22443cf45d190ca1742425c8670ba1212643085d08ab7213c2ad48479096156a422c84d0ab51446423851090872114288481d909214423c5c8430a210fee40e83fa80071e2c00147838f06000a7ebc70f035e3f5a82fc175039b16940e645b18b3e16c282ec01705b513fe2a0859709fd416e0bd81de8ea7168c3a94e358b4a38d2772c5ab1dc93d962d38f64a04315248104ecd8b5a3b32799c20b1e653df62d58f7c9ef7169c7bd478980661e22741c6191d053a4e1058e928fcb0c143f24e538b56394a72ec5a91cb908861028220843f081410f43e7878e0f9a1f6c3c707d91aee27886ba829f13cc0a7421b840a086a10ec2050439086610282188463081c11845c78b4e171a2e2c5a70b89170e2d385c28b83169c2e0450789da141a280c4ed0a011416276850488b30f2c22c43e9878e0fa21f5c3c707d512ae2d484aa8b93169c2e4440987921022141c209050512b62d484ac895316a425444af8b5212ba258c5a909611da62d587688ec316ac3b047658b561d9216dc20b05b50b7610582dc85b3082c16c42d584160b5216bc20b05ad078e2d681e283bb16b40ee41df8b5a077a0f0c5ad03c11d8e2d587628ecf16ac3b350478a8a411a7a3c6ef1e8d3b0e1048ec29d1f08247474e518a8a3942722c5ad1c8941660bc819a83cb16b40f2505787fa134c2225055889e124a7d3cfa70df5414e26c843ea0a3177c326504f8b021c0c81b4ee58de23b92826c2f105e6360a825c7fb0f7941260ce81a102c63eba788c5ad1e213f261e6843e9deb1b4477a47bb8f7622947e450478b4e164c26b85c29e63163c798503b8da240ea822c1a71ec13bd6275858f1de9410e41e889ea083069c0e0503f8e06163c3964ee38b3e3b8a77ac72d02ae3bd2774c5ab0e3e3ba2410c821084103a607480ef004140f6220843f0c1618ac326503b8b1e3b9a81cc17b1c7516ce2cf85b2a06f14ec81650358e123eaa819c1eb033940c62c984cd09193b3e2d381eb1d9d40be381858f0d9240b637d8885112f226444b872ca057221437b44278976109a42dc85b10ba20341a083ac9edf08147b7502982a23cf238bc7170e2a17c2813c4cf091940962b285770e91208e4448822a047217c79887b990221ee2810c17b03ce024c0cd501f834e38ba80ec6fd1e26220a80dc59f0e1e16cc7838852914722944518f718e1e3dc278cc5830e1e06a41c28f190a1a391a80cc70f07063c3a7a0c5ad07fa134c7a04f798a863de280bc12304aa048280ac0cb0041404e29d90118b063e0a27dc4eb09f5403e2d685950a8e07ac2e2500d898a33ca805c17b03ce16b41b980f503c53b5e2d28ed6a0133b8440350078cc23e8a213c3f3084d401645287bb1c5d400e0fa8e72a00308141894fff82ae07027f9c3131fe60c52773c1571dcd3ff635e85028f0f000c42887869ef31b7c7bc450389da16642814ffb8372114c2bc4f458b4a3e147a288529c5f16941c38e2e9ff30cec37d4ff789d6054427e47b190aa22643d881c29feb190c7f84ff3808a08727f8c33b0df93fbe1a581989fdb152404981450286029406a8043007e10fc7f5c52b033520f642e883c8f4f20443d3482d914a20b27f3c6270d553d3601b80cc90b3169c0f58f4c8f4715642a681c08a1712fc2c1859f08963f9c3d187a5114a21f44168859093e142c2d84fe989d614dc0ab86cf0b1213f227fc4ed09fd3f9e06084b902451f3e27687ce9fcb0df41d34eed8b3e3e147768e409fc705440d281c09ef313b42cc8f789fc305ec2d681e703ba06840ce80e91fc1392e6cf825b1c953f860b08fae9fbf166c3a44f558b4a3d527eec4ed1ef13f6e37d8fc59f8a225a7ecce411f823be44034fd7870a391e2d18e469fab3ec437d4fd38e063f420b2c16d02ca00827e8c6c91f553f3e2cc87489f9b03040df4fcb889e15e276fc53b1c621b3c76f4f158b3e16043818f149f931ebc0e14fc782ae16243678ee69f8b22644424fc38f6e217444f4fc18e123efe364872c9c8f391c0e64fbd8ca2355a7ddc54303393e5e2d5876d1f2d3ee62b1856506d53ede27586c709f93b5e0e68ed707553ed60a881c09f67024c7354fb19cce22127d7c08700fa00827d6c6cf0df53eae2cf853b0b023b8a3f8c32b06aa1fc43fdc8990ff51fbe45287ee9f531a7c7d14fa79e12220a7d2c3f31083229442085109f471bbc37885f09f431d143a386610c221a1a77bc37b1db33b6477b4f9f8ab2)) (q (ReplayFast.packedGroup 6 0x351468582e71a4d1fde7b887f722e9472e15281e4a39306c40bf81dea38f1b4444050858afa42128e2c8570b6541960d89064a0c31bec7e28730910f14cc2c484c5018216c444388550aae20a4733846b20c213f23f5cfe902ae1faa8e1c64500ea47063ca8870a37f00dc067519d889608427e3c5371f8d46668cc919d219546f638c836aa37715cc3b251b9836e0b62898cf970e261bbc3a291310e8d46de35c82d8a0fb060483e51b581ea07828d1c593234546c60ab85890d9e46c280cd0190ff6229c7b851b382ae46c629b906ca35f0e241de4f4b8ede3d2a8d6c38f217703d40f14f4ba176171428c851b1e95444e88986fca357151426e8444a17715942b1839321760e4c3b151a9871e078a7d2c5a11f49469e3638fd4a34b151426e85c8a347136c2e351a1818216340e14fd59faa13e28ccc1752331467e3b78d6aa33b1f0c3fa519b8d9240d28ccc3811c71465e33d872e9c6f0a943b447eb8fd638da7edc6c91fb5465636486c71611463e8c79197232a36d28cbc285052233328cac28b19a1463e6bd918f1aed464e14282931b8146461468dd6a31f0a1c661518d808a3c2e30c82208ea715342d944378ea63c2c2d8442d886e10b4297518b8c5618a4297515b8c16456a8bcd1791ab93c4e78985b0a313185411051878762357a8c2c5850d9e41b28c1c3cf09f546068218ed4a2ff1b3c4db517d8d923e9e3818fa70e9d45ee37d8edd9dba16c28bccd4505d2349a8bbc54f0a9a391a3fbc7f7115d41be29b906e8fd720f43f55175870638e2451c8a311293f6e7ed8fc0a2e71b1c29b86faa2e306a42c781c2a2df160c8b6c53b221141062c1904091230dec0ba8891074d455e2c1915710e545ae3dd901ea2d306a40e14f139e26214a734ce691fd10be641f87ed05f1459e26280c1110d45962c491571c61458e363872ca2671c4c1c691331eb13e8638983af1f423e5c3a287470cfe18447d15161a06e3be43de50618d7a4182802c1bf200a1eba8afc041019945761098278a2b718243a151598cce21fa8abc8551dc241028aac6b50dd1454e7cf8852a2a30f2c2bc514f8d8e3eaa8a6c6190dc5452e1a18276a27f44fc2d9514987120ee28a3c57d0b61451678b8e3086d30da43a94fa18e260ebc7d08764a28714b40f251419c6244fe1c081af10a63a2c82f513d8fea1fcc3e18e2f915238ba89dc6152273010411051378c8e19242f85135845209c2899c7470c223e5c8038764a2631844374512f8cc217c2896c84b10320f4a895c71f06d544a633685f0a19303848648210a24f09fc1b6512581c2072a351cef90b0e1cb234ec6a30d3a17c2891cf3d1e6e1d040b491218c260faa07ec021036603f40ee511f834e073288ec4090a5d446e3738e229faf05d47eb5115a22a13e265dc0c1079e32ea88cc7091005445e27e91159cce40aa889c81d111944460ba8f73108622a2868d0d10395395620281031ca910a627b8428a21f182c72185df0dc944360ba81ca90030d5440088a0a1c31af4870510ba082442673185b2a1c343844468f350b65441e05280cca20b211c37d51038e3e1da2880c62b1c8543fe040817d033543f642b90fb908e43e619b86faa0eb3b8477c9074a1ef1af437b50f58aaa11aa879c44b100543c628c852d033543be02183e8a1db14b40ce50eb8aea124a0e7c0e1039d3bbe1f98eeea10315f429984c1079e4202842d08509f943a61f686130925439e0f280fb81f6040401050e588361bda871c6430ded438619986faa1bf08a403450dd8122066286dc0910341436628b852b033d435e30d8e9c9cf70c4473d8318a1ab14b40d050d382f60682868c50f093d433e1e68442a19b0a7c13e827104260082865c381035e417a864c5570395431e1fe84e4a18b198434350c39dc206fa860c529096121e60708878a17f010c1f54f99893a3e6425150bd814a034285dc52d03bd42e64118422a16f20ac3da50b5873642ce38f8762a1631c5c2bc50af890603427fbc6bd1fed42b601f80cca15738fc228848ca15309f41b650a79c560342852c08f07be10fa7cfce8b1e1238be7cf8e2e9caf14fc72b50a38d7a3cf2850c8a71df240da84fc4eb088a11041f883cd0f16399c27c509d836a079284dc5df0dc54266387874ea0531af4814509788a6123a84ac3f3093d424e3088684a12311442bc508f814a0352846c0f902851ca63818728a11715f43638e31211339a427c50878b0616cc0d388531d16072a842ce6710aa16ca841c7ef1c71420627d8e6720ff21542d848218b0a0f3c41084faa0fb05fc010507b86e641e6381874ea0ef15d425850758f461cb2839c61707d541c67d884f88ddb113c25446e78dda175c373506f8d8e161c836cfd509f941ae1f990698896127a833c5b11cd213f2832c17f029d418e1b981e4a0c319d43a150498f0e212a81bc58f1e413f9605480d49f0b19b41414f6d8092186c1104f579d3209d2779c7130ec13bbe225849c9dcf011c1f54eb9889e12aa73fc4710af139be0a88f3e9ccb00e401e850080bb01742974e5b82a2141272bc5910b813926022850498fb150c82448a58b0240da44cc5891dcd224e2c08ef29123167c7ab48898b5a39ba443c59f1cc922062be8eee90fb0ce47f2487b866a38da43cc3851c9121de2cf8f6c90eb1db47c448738b3e3e12433c5ff1d71) (ReplayFast.packedGroup 6 0x90411a8bf4a5372fb460f823b17f54a4e0579292a53345dc4f552978216013403952958816116c26f52938b5216b414e8271025a497a93dc27324f60ada948c539168d4a3e1be85ab0b5a0dd41bd8a72a51b0e1c1c18a68a517013c93c5289870e0dec943c381164d4a162d585a70ef54a0e2d485ad014a049c92f52818c3a191293fc05124f149f60288226a4f7189c2d485ab0cc21aaa93cc623044d49de0528106a4eb01443108226a4e7069c2c181bea4e312fc56851478a66451a937c7b10b6949b65f1926b8b4e16b40fd52698f261f7a933c22724cb1914931c84f0fad497e02c8106985b497c6168c0d049a2fba89ec5470b890cc60ba8387227a0cc2722ce4507660772930c2ed1b25497e92f8c1f04a22fb292fc24904ae2fd274ac02f07a63a54063525d88623a6292dc81b0f2d46d61c791b49ecb151c0fa8f64a4a70fcc25d849ea49f151c0fb819ca36b07b48da524d83e60eda91ec6b505b148ee01b8127217948d691a8b7709762e1a91ac4b709822de290ec4a9096204bc27450b18b3642c2908c539097616c28eac149015a00828adc5390b6d44ce2a1808702d2066a898ccd11af60a5c6eb4f978cce2b5630a8686910f010406a48759f2e1bbc3b688870e8621d456a85d90e261d1c2cc92350dd1221e443859b10ea2b542ec85e70d0d221e43a8ad51f2e0f1c28c876d247a221c8984e9d8b32166c74e4fa982520aba43acfa90412082c1b38205003a002c43a8f970a3e1db438985ab249e44cc91d8746a267002c00c90078b3603527d4c209040a082c43a924f1f43002c00c80cc95ab3e5c378876d0e261d941de83b90692456c7d492510d523e842ca91d515aa401c26f91331d023832803c5290a32401a8eac6130c2e1d0a803c443087a04e42724ad58eda44cc56a4c818982475256ac76d0e263ea4928876507720ef47d085950af63e5c8038349242249341a48345032231dc5578ad50d9e494a63bcc81049a090412c8c7699034874129823b1901496692c8ddca43b487463c52599b2a0a4467752118dde49643a186612421496630c830b0dd1495e6df8d8d050a375292acd8d19ce0a446ea50078e261db42cc8f95200d494e4d38a0515ae2b5456784c502ae419a928c59b0d021d1a927cd811b6e0a2c66d5237a46e3652916c31902960b727d4cf970eda1c4c7d4428da49e48b4666828d198548b6147922ca49f33a46c7828b1b8149363b687130eca1a7c7cb8fa30eda1c4c7cb86f10eca0ef41dc8349053e08c4002800f1f42166c06a918f04320c2c925c6150e85492611d82411af5491e00d800d01a9484630a9211043949166e78d87052637fa921c03b2483185410e523f86860ee243ac875247b1db491ac3450771419e2999066a4530d241dc5227869e3712912c7a710bd485e0f481de910f14043b69229077921d61618f970a3e14643b687130eca16ac43a888722621d1c7438661244a484490b9235244e48ee1de918f03da38ac0dd8eb2a46b1db438987650e8e198410482830036401a913c887246a401c389876d0eca3e5c3a39225244e08248c75239899a170291bccef0516371291ac2c310ea221c389876d0eca3e5c3a392250cc2489c00d8283231d48c60fb8f7aa45f186410d4887a46248bc2cd85950b320b0c43a876d15d2286c59c8b3513822cac0ab8886a4631db489947ed8d9e1fb28add15b0c9948be16188751f2e1db41de83b922660d240c892270b36165429485190e261d949179231041219b4141800700361aa410c8fa309ca456c2228e812467362c67282911ba548c68c78db5199a489414a8dc0a45f0d3c670828f051637fc9128d86a45b0a5c6bb522b80820862899c1f30779401e7cb85190eda1c4c3b291310e8e3a1c80348759f2e14643b683671f7208248989133078e140443a922983120ee2913cf970a3e1464389876d0b56034c2cd921922614896330861524220882911ce2b21593a1e2cc86db1d0e3cda910c1a9113141fe770907e8fdb3fa40ab883f0fda0bea76ecedd0df9487e0458081004148761238d6ca437005c0b752199c5647940665217803a007c7d152158c2a086a909c03f02dd4846005800d1f45483e2c680c50389071e2c8853f0b8906f60de854f038d18a631486f2a41b011c010520b8b0214ec2d952098eca1d9c3788f48a40f15fc2d85205872603a2901c5511085480602190bc9c5b21544148ee10b0638b28ffc29d04e947f602280490a0147ee38f8ae8a2ef05d429d838722ee454e8a985b2865b07fc101832ca3f308a401051f786e6417a8fac20b04120d9c48a47c18f8220c43df85a501c20fcc4218551093d430e3de80c10b1a430a8f9c6b523e318443724fa1876a3e828f7c6e50c2e14028f6c5630aca0db21b4c38706d2407a8f5c22b0c6d47a627387cf09c90606722818103ca22242ba84050955060629581810956115401047cf8a821f3a8f3c5410889479601f80430a01478e03f80f1027503a68e480e8a3c3182413a444784520aba074c0e903c347240f181e10302111a8efcfa30ecd477607580f10041476e044807f004147667a491d78ec63ea67d48764a35b07b48d6514582ea069c1c39145039947561e7857d1cbe20a483f51d3871606d41b551d1836a07828e7c51b0a56110a079c40501e612aa8e6c00905b1461e1d79186a2eb))) (q (q (ReplayFast.packedGroup 6 0x5e40a750ed8a3243b2970c17d00d14b7e07890df8802437a96ecdd11bb64b6e27b8d129fd7145c7f552d980b200dc04c52d78efa3ba296ac5490336067404b834a9f5b14dc7d648e7914e1fec1aa48e589d61614422478591ca239c01045d182d64b4a03dc6cb0d820b2c3c285d080f301e4000807aa0e31b2477546ffa0e21bfa88cc1af22314b4e1a390dca5a30c6418886b505b9397607f8e5c921324244858020a59f05f4041819a9fab14f42c283cf0d9e3f52966c097068e06628e8c39523a14b2e389876323ae146474352c98dde0b62963c54509a2170a962c58b079e469a961cf3d06a61af41e686ff258339d421052bf8b463c2442092bd8aa61d3a95ac4d50b86145c28d84ab0aea0772957c58523054a962f18207041217a435582b0a4c3160c8a94efd835e3bf2410c5351041224e3688892845f081c11750678afa419a722c17f1c8946461789260a14b0a148c8508b8a8242921fdc53321150f161e283faa53f189c75552398b2648e290bc17b242d221e054888690cf00bc433528382f64a0a1a9c53f06a548c62a392309e9707c47a5518d861e463294ec70f06f21d3a7a3c2cf1e8d4a4e29b926ca2cb055c8b2528d83ee071a941c1e91ed53ab62768eaca4f712ec1f9849ca4db40ec2ac8ef4a4d706d42d687190b3615e2818c1e702f606847888fae9ed3112c9294c778ee2071a626c39110e930f60a2813b01f2137a61cc0f9096130ce1c483b6984b309448e86c7124d30b62f085d90c99309636786c912d5300e048864e97ef19ec4af4beb868a0eda5eec3c7079640c25ecc53f0b223cda5dec3cb079213545ddc0f909552ede1e383c90bc217642a284dd087a10fc04a864c975f13645d74bb5878e17ac2ec85430a023cdc0b586e495032ebc4ab486598ee2a044328d730496321a1afc35f0af12ec638c8746839f0e140e74baf878e0f245d6c09316c7152421f4a8198ee32446be82391b3d23f62be87b1228d1cc64b0895b079e25b222ac0ed08aa12aa1a9c5910a010d461a9855906a119a631386690be11cae395854d0e611de62a38f7c8ad3038488645238632184418886b50dc50cc6198800d25564a8453b808914ea23f4054924d01990cc653b92a101524aac29188fd011229d41db929324f60a7c1148ec30ad215ac1b582cf059a199c10487790661148e04492a1255629dc53a8c330a4616ac2d68a59070e2b7253bcc15255e301a53ac3891d8523f662a8089076a2f8a291c0890a462fac5d888fd076a2eda47ecc030a4723f42918089175e0ed453a48fd8a4623f253acbd9175a2f7247ecbf7177a092c61245238112148c5db83b5176a30923bcc56b0ad200dc94182b50152008414182cd06d5148e1338c2c8113148c9508c15011249b45f18133177502265f28523254202242d38ac30b5a294c2d5917715910fbe021861307dd02265f183471502022494f85270a2a49ac0d0433184f209c431682290be20084305803f063102265f2834701122d8c53b820b059a0cc43bc8020866302445f28523019229dc16183470a4e14541388223034204dc61e88fd066229d2044c5270a2a00fc044819e96c70d1c2918a7b80fe44d253bc3470a463134952829b04e249b40998be294eb16a42d385ad14ee29ec25b8a7491fb16a42d585a716de2d8c25b8b588ef316ac2d385ad0a49148e61c83470a4514964aa894722ee23f2291cc3917c6148c94f929c8a472f8c61c8213042a08149358303061e313495e83c70a4604cc09480a9256a3da2291c205150215a42b5836b251a0f1c29286bb0ef2199c2f88667078e0814291852505360a8431b929b226e04fc23d8e98a57b4af4540c5ab0b5a2a0295ec27d060615a42b5836b17c630e41508515061e157479b8213040a2f942d585a70b5a4a7c95a8161004225544a388fd11be45144a152a58ad615a49524c4d8ad615a42d585ad06de2a061ce8a8098731454748855d257a0c24280830b17ca4afc5eacbd5189a13dc61c52bf8b56169c2d68b6b16ca45dc53c52bda57e4af410e52bf8c2a18643bcc77918a94af6022803b25394aee56086c7158d4ae6181836aa56f0aa413b4be597ca315242ec1ff10b94ad6291852721bd2eb61258bac976f2edc5ee52b39d561d2262bc1350199300e6018c25046a08fc1208bf7177a4a6c62b52b184120a0c2f38020a55f0a145f952ad80160352955cc47182a0a4c5f95241808249025f7cbef03f94aa630792a780820872952c36b15014a8e150836ea5432f2c9508bf295032a0461952a18522305294fc5a70b5a02440fd4c818a7a320294dc60f25354a762938515033d4a6e136928f80760872133c26725354a362b4856b05460dba606c07517df1e543e64bed8bba1a1a3bcc5690aba1d243bc4be5873e4a123bcc5ab0b4e1de25ddcbf304962eea5edc63104612ede1198bd9046a09345ed929b17c92ed61198bf7046a0934601929b18ad2ebe5db8baf17da093c5da4baf84aa09245d74bb7981a2fbc1258bb6887710ec04c422f8bc208bc01052878c5a08c25fec62d0c992fee3bd8744950316ac2d6928f251a4a1c5404beb97d630345f6823717f52fae94e8beb04922ff294ec23d046a2fba94dc62d1803016c1184bb197622fec5da823917d92ec65d88235047e2eba5d8cbb104962faa5fad29b17ea2fac1268c0097eb) (ReplayFast.packedGroup 6 0x4f1c9e98e35065e1bf41d581d10d7e06ac028862104820b2c24b82268dff18ec824445d8bb200821f0c3e10a0d0cb642988551df21172025cef700963e1c50d404b948e0b7c0258f87035b1b1c2c3853709d6169419c837b02ea4e148d3906f11060f0c0198e8b0fde210471a81d1065a06b230bc2b9057a269a237c3cd0dfd012e9e18a470a8e2f941cf84ed0d1a071c2c8816b0c2e135c3ba8bb506a61c7c23e846f0af23e1c0b58f3d0d7a3af40ce817d0096238419c93b29d7b0d1c9f14617948e0b7c0b5868d0b22151c1a98f3d0c2e4d4c0cc90591d6e3e1c185834727c610bc6a28c6f1a16349c6ab8147004a17ec129815b1d7a07f29f1c65125d6355a0e7c1af039d4f8615e83a8a7bf14dc3639384a7af02fc0e1404b83723a8c0b283e31cca012a9e0d1e5019d4de61ef8e6523ca012e8fe804aa16f14dc36390609e573cac0e64eef896a3bba582c44b216e11a2523ca4727824f5c58c8b0522ee2c42582d379148e4f0458293d7073e164c9ef53c1a7c20ce49e04fb78b0e3eda9f0d3d7148e3e1c50953df8eea44f29eec51d0af139e673c86f8a7b7161c79053d996ee190c56753d7948e4f5c77b8f8714153bde19c8ef6a7af0dec1cb8d50a7ab13342e153d189ba1a329e4c5470b8542e685c8856a78f05d49e3467388a209fc33953c786561fd479a87c327a14ece29e837b2765291e9df93c727920cf476d8a46a7a74e14441888d1d163cd49e8ce350a9e16ca9e7c7011f554f362aa854b1f7d4f2e2c085b2a2f714ec8bd53c9a78e4de42a38b8f208e3d942c985c3096613345c189e51732038429e837b02ea1f040e853c786f64bfe364833d074e202442393c525fe153c7aa53c58a1a1bea22ec58b100611743974ec18a023b0479e53799f0e4de45084d4386720eb2696cfc3038531d66a18c75049634b29bcd379278944162869104a78b3e1c52553c39f0e290a44cc5370d9e22629e0c37f0e063c029bcc33d26f122660d38898a0d312dc83453bf8a760ce444853bd866e2bf203dc14700f54ed61e793b4a7770cec56253b995f23f545a453b7866e2be29cec44b27394ed629b858509f1433638f8397220643341b653b38df6223c40783a6880305f420053ada74615e28cad3ad232a2c427e4c4b31f914ec687892d6a6f30dec0ba9378a75f162c8cb53ad85be46543678b9e8dbb1b7436b85f0a22b14dc88a53ab8f021e729d4c33d1eb943de31c90f689a3151426885c0a74f05d497d53a59cf21bea9d1c71f261e0db422cc67108b14e8625c8e5ea73f0dfc83c539d8972127a9c7d38f08d94e6e29f8ebaa6e34dc49868b14a73315141fe84d1087d3abe1e48eae961b1b24586539797b244843a453958a7e479483953938c26182421e53918f361e42092c7a5024939761fe8e5ca71f0f3435e8bd8a71b1354346538b850a36529c4c775038d4e1e3818709164d06b602981ab035a1e0c3d58158a70b0ce437d53838c12192a472c44b11c94c8e2c59322a703217402786349ebf162c33d83a71eaa201c2ac8f5ea6ff1b7436b8f22a6fb1b6c79e537b8f0e1f529bcc58b25fd134e2698432a6ef176c2f686e4a6eb360c6f182e71a2d20064008f20a6e717642f586e4a6e34c343678ba0a6df18cc11845e18bc217ac37992ec961b1b1c586536d8bb6178c326536b886210bc13c90d78092435a1f3c3e907ce3a6401e860d04f14da622588e5114d4d9e387838520394d962ea85dd0c994d8e022821ea6c3084c18c535f89a642321acc20104060d629aec045231148b69168312a6b717542eb8724a6b3052c16d53578bb617a434353558ca2353a839c53f1d7641cc1a95353886239941f5440188023ab29a8c66705054d3613c913726994d3e1c0838716794d3613c82710c5a390a98cc76f071a4c642e253218ede4c8217fc14b05fe0b627dbc5371f6d4d2e1a483b6a6931acc39253478baa1794372533da67a47c29a2c5d50bca1b8a9a1c7090e062afa999d33d26654d0638487031681145628a8578a62b1ad498a533f8c22184c283533d8bae179434151198b4a446299dceff15714ce62008444a66f12dc903517d866e45f2068c0a901a14cd630c821ea66718443714e2f8f7e38ba998c14705954cbe3898746a65b190c2c283cf0dfd4cae05782b69cbb3974257932982060082993c53b0afe1b3c84453259cc23c82988d31111294c8e3849196a6430e341dd531f870a4262394c6c70cf61ca298ec343076d4c6e25b8b5ea18f110c8638440a633146485953179dfe2c2a844c4c1079e42242d853158c321b92989c4ad09620ff427453119e1241e2987c5ab0e3e39f41b6530d8d8e1b24585530b840a0c42984c4c113a94c1e19b8edea55f05449575305842a0c62972c07f25c94c0e732819aa6030df41ba8a72a5ff0e9c7aa88070ab23be47df4df19be2353297ec2bd07594bee1bf8f550ab23c026efcd410b7e377a97cd2f51ab143d62a690f4a5ef34ec6ee85bf1ba54bd670f85bf1c1d4bce33d8b3e9be337c42df8df89fab0cdc7ea4afb95f61b243638af495f72bec3678b68a5e30a0c977c5d504414bb61e484ef0a5d4bae517864314094ba62d584ed0b321c4c71550598a86058c82c46ff8a6e1bfa973ceab0c122fb2972c0f10452050c034840509bd4b8e135842f00953366166814e995b336427b8cac829f)) (q (ReplayFast.packedGroup 6 0x2d0c5788fef066e24f476f8b50927b24f449f93f117c93fbe3fa853b1fde054451190578b06442a79cc53b01c61fd42bf908121522d2487f81a70b66214c42a8e8b1dc23ce40a890d49e7315fc29d85b310ae211c42a882910a63a2c2a487f521ba4b5419981710396036437e8639239e415c1e6931b21c23eb479c8b5aa1c32bcc79ccf391cbd42a6840857f0a7642a40a890ff034e16cc42988551d163b8486ad2730172443409d50a9865a16642a1857f0a7643748708f3ca103038c1a5819902a215fc29d87f5221628a203dc33b00f52d665ac92611445038e3fa80e316d9196628c90d481c7038c29e87f50cb2069c2c185b310a6215c745884702ea3fd40e580d92102024456250818b0614f42d988551dc21fd48d58ac48cb3038c29e832d1ef21fd432c92d3144613049038857108e28067fa8a008cb3054451190811449038e3fa8b6d0fea43fc071853b24c22dca320c53b24c1038e87f87f5282e2db4071941a88cf3a8c854802081c70cb40498549283a3de43fa8b551296253c5b380e3158a0d1c9fd40e3834e160c29d85b310a63a2c0ba81cb0b4a13ac420805307e225244a68857108e215473388291fe23fe431c861f0c821b04222844320ae12cc1e68b5f09f6112c071815502a6200c23386592091506e3fa941b16d950760bc81610335506e3fa853b0b0616cc4298e8b2833432c59154178fea2d228d5d1ab25a54fee24b8fb30a5a05f49fd53ef81724fbaa0ac151037d504e9308afca82338ac06a540f87022c829d9c40b0ef64eca855c59b09b2025427f83d90daa110432390ab226d50364218856a7ff3cf428385411d314b961f18506a57b12ec5af50ff8fea28a27abc54321fe14041f180209dcb1af49c24c6d804e18040fe4c3d9e024fb41d34a1f82962246022816e8e833b949c18e430e811fd67c38a1f27fe0cb44488c3d012214f420585a5148a29342ca8f650a8e0dfc51b85c309aa05d419c8a3d07e64afc3fa8883106e0cbc9c286fd04461af431c8c6d14223eb45218f5717b131b67bc92d3255e290a61ec779148902c604890590a8616643bc8c3d23ca02c40be92e491230ce44488a1f01224ffc29e832d14223de41a392d3148631b40a88e310afa215442b8e67108e13ec20d86fc880f101c0344d41852e35023fac7f50fe6207445492bca817214c8ad540790a21f5a50fcf87280e28121bbc37706fe287aa04c0450431501e9ff840b0ca2190c6ab54058ea60e9aa01ce3f0e91500625d8a3ca7ff3e1c974832d0b2a39cc5174cd982c23362974cf8727fd02c62cc84ed0b561c6475180210af24ba4058813a97cb024c2cc905927f22f9401053f181264fc29ffd3bf14891d4e29d8752a7fb0d1c6a653fb9d4643325f2d2e917c94fe62a4816926f14fde7da8f3c8ea720144068f091e6a1d4a9fac54d1e014fce1078d28a7e305f496f53ef8276051406c84b3093d4fb64038ee10f454fae0d38f54a7d31af49cd53e782aa4122999c23f2515224619e853b11214cb6105820906cd3f3e36f8fce9c6b155c71a52c581b2050a196c04b065a2dc28d5c13b02a202e493946a38e121a8a196c32d1eca44563be8d5e9d77211c29e86f6994b03cc751441190aa3b84820432d80962d5475d832d009616942c593e709d61b1c29b91ab265a0f3c9dc84f902ea20dc962911510820ccc9dd83f308261044048849716be0fa426a8ca4a3571b1c2c591aa88df3fac0cc843f066611ba8d5c09309ba14dc27585470b4a05d484f91ab0c724cca9f3cebb00962d9a8d5c0930df61bdc19986391f6614ac8d552c387e612d42114ebb80962d54196868d09ba012c75d853d16913aee025832d0d1a137426a8ebb0b164b0c5a485a516be2be41f990f902ea220c44288411df2154c39652c38d1a135426e84b30b2214fc2e8816b20e639940cc83331692164429f8b5f158a0fcc32192c29d7714fc35e86c91d7605ac57c5333a22a220c1e6884107e210fa196c04b16aa0cb43be93e71ad64ccc33d8d68a7cf012c3638b66a21b036488653c780c208c29d8d05900412fa630986111e6d0cb63be8be9278e012c5b68b550a764f2c42b832d108e2c8c9d8883315f14ec60258b6d0a7617440b58ac51fea49845a48b7301264ec29f2c15120814f8e5778ff5154520ce36490f88f8b20cc3e281caa7a7184c34253c7809628a275cc4cf1d714f0e35e8504865b215477081a70b4a1c241969170a76719446b393678c862b12996c04b1691460e2ee8684a0973dcc4464839a0f220e47db4f739e6a482a44bd1dd02751c36363903487eb3dcc44b88a68657412c1ab407b8b0a14dc27581750b4a190c9968ff526ce444c441888507ea1fbc7848e6706561d3c8c1870d00f543a602c8020a0df14dc804c5870d8e4e147e28f209feb14f47fa4f5f8a6e1b1c7fc4ed987523af680481c28ea71d4c3a74cd9836e33625f2c0eb0275291e19c8ed891c343a4247404b8672012a24bc08b02ce0662025cedb00950b2e26d868c83a316340e8404b8096292a0e8c0c5038506b6064813c83571b1c790404b9f0e06ac0258a4705be07440b581ad148107460d5804b148e0b7c0d68a410672012c0d5854302ea0dec7aa83a70a9e15644038ef90e5a1af479f8f5f146906ae52382df1dee14ec9e5885f101e215c42388530fde3a2c19c837b02ea) (q (ReplayFast.packedGroup 6 0x35ba692cd231a4a095c694510ba21644c41488ce8a2170a5c1498cd09a9f363c88591309a7334e412682491a9d34e669f82511a714c2e319911ca56b1c4c2ca876b0e8943ce2bf84c50b691f162d0857f21e5104607b92b503de15842b284ab0a560772108c4bf0822214c3e28210a60f05ec0f581e2a60b106c1e94f2b86f605d40d38f2a9fc33f840d890309e2f432c78b920a9f1b3e3418a52e18b0616ca96fc76f07753e460698f90882320b47458410842316d42db854b04214b662c085b4a1bf021486f52cf812a4b7a95ac1ef25692d662998b58a58b049c96c52bf8a924b3a722c1b11c8948662769218a1c714f487151238b32448a3e0c4bd0f8144462d19110a57b131c5bc52afa7a6123a951d0c10ecd49ce2c09325279548f618286b50dd5473e784931ea38b05d472351aba5460daa108c50d04211f162a785b4842303843e28210a30b1aa48a8515b898e456a8a8c3972205453630c86eaa21b0cd47a9510b852a330a884c60f21ff011411050e18c221baa86ad0c91bb90f8678583e1044143461e583c7092933fe381872e995732ac08b8cfea1930a4c6ca50b989e613c416c50a98d52398284fc6bd110102de13e80b6a1034af45a4506d86864c1282bc0971fa91a761a3869c9fdf14a42574feb808203427eac549239e067a73dce7b04f13f2e0be819e9f6303649294fad89de45427c6d14d06212d164e384bf16893ce679c8b489eeb38746e182891bb53d5e26384bb13953ce626389ce9d7713c43744e7584164c2a4e6c9d11ef22732734c0831cd9398607c8e2f899e2f9622784ac97771b3c87c4baf9cc21cba5acc57d09f128ae27984f105b9289622793dd096124f611492e08feb0cf47c6469d812e39b2287c06b033d125e2d48fca88df20b474585590aaa43421f1c3e30a0103fe07f9328884b2054436441181c2432428784a081db0e5c8eb40b188960384868407b865a1fd403d8f650162102c24b80ed00d602442088af71586190c19f8425031a02449aa44259eca2b0c19f8643144e10945b286cf1fd23ec437c44259eca2b0c3218945128e166c2a18f3f0a021af436a86db079a10941f883f316ba133c376869d2765104620880b10fea11bc3fa807b016214f407680910a863cfc35e936714523aec2c191c488ab12ec85c9210884b14f437c8e75084903b603d8f650fea2db40768411892e1fd45128a2881db1fd451487f500f602c429e9059065a24f422a815102d203b42c184110b6103b625992bd1452253c4a5844f035a03cc05c802101da04f222ad0590a86166c86e8feb1e7e0ccc35e845522f6160c51444558a8614041e384b3257a252c22a8f56944b2be45008b66927b125c05887f506960664237c15108de28a224bc0b10a7a01ec7b287f5065a16947bc8497012224f45b28ac302ea13ac321833b22260fc41f98b5d099e113c5dd493d892e0244058853d0fea43fc2c185b310ae211c49e449780f63d943fa8b6d016214f43fa90ff034e160c2d9885510ae3b844238fb5092d24f67fa8ac4892f14f4969819906664d9c37e446f8a7a415a0d6c583221249ca058c07b1eca1fd40589417012613640d6849715ee2d94367853721f222147338fe908dd125e0d6807b282e136404980b11eca1fd429d846f034e160c2d9885310aa3a2c77093e501264b540b892c5039506b603d8f650fea2db487f81a7282e024c03d84d90a76160c2d9885310aa3a2c77081ad02a249cc05c910d027906b60498549283a13645d792d3259e066c7f58171088a10fc0e5936d07b603640d6802088df15242d28a0d144a289c367833702ea14dc2be906d213e054431c846e81c70d1c24b40b180f61fd41968543282e024c5d784d909fe0f6481e894b215501ee3fa8b55127a28ac3fa807b1faa2d9a03dc0b1065a16542a385c309aa1fd43bc893d0a7a28ac5b38b73129a25245af8af9070e05d41f9807b257e2b1441b92af25a502c60588a2b0fea038c57b8b59144d2d4632183f310430544410493d8fea0cb449e859516a12d36290817d1ee928ae734832d0fea28ac5f28779169a211c7178b72969b1de45b9853d081605d487c87f70d7a2c8c5ec939b0e32011c5a64be581622f92734c32d0fea166449e8b519ce62d225a6c599272d28ae7bc8af881631fd40588a2b169a4c1c5a84b4d945602c42d7893d0fea4c9c5b34a2b816216bc49e840b01c61fd457893b915e928067348e309233190c19f86fc81631fd45aa85af127a14ec3fa84c10afe16c442a88571dc2211c48c80b114020cb42a1853b1a962d32500c53b22a628aa058c53b0afe16bc49e84c10b621fd4071832d0b3228044298e8b0816253c4a580b12831352e35e90f892331fd42d780e3127a0cb42cc8a0110a63a2c205853b122e246450690cb15be02c4a094a0190ae211c42a8ee10a86102c29d93e321f21af479e8151208228025accb650a6e055c19b9184927b1fd449e8b6c9443462c326493d927a1fd429d8a2116b2352c29d80e30fea15fc87f94130b66215c423926116d64ef47d64d4b8a761fd45ac87f5012641642a4853b01c60cb42bf877b145216cc42a88571dc2211ca098b4d0d7a48f437d8d4b05c641025a6c5991e71288629d87f5169a49845104f39a7ca3cf249ec93d17cb1fd45b6493d8fea24f40498b48927b038c3fa832d1e72) (ReplayFast.packedGroup 6 0x150c79b5265848e4992a48c5d71c4d523e69b82891a754996310841b0bfe499442e5267847618840289266a91b21c43ca8076a91700f4890548993b603144c846eb8bca1baa519d489146534c618e8d30a913030c4ef4d2181a60bae1758d3a9967348465982851961348614882871a410bae65b82871a6d057627b8033028e1abc175815ca90f07d403d488981f62222841c0e3004103f60bd80e3068e420c0d0819d09c602040b080fca90b3a442824e779cee4e127e1cfc11f863cc2a41c1eb271149be2c181a9017e49ba990c1f7068a4c82a40c1fb27df05ec84e48ab87e6112c9f78e5e83a705d41c381d289430fcc25e84a08a9714ec25d854b24a620b44188853115616c42a6874e8a9714ec2aa854b1e2526c682b89b09f4f14dc3638fa69813302c604831d17f151fe09482b4a8fb163c8cb547b8b0602fc15e8d38a10b1b1c842538f8f6a1ee441588a10e5e1cac2aa938ea75f07442ac93aea54706d42bc51bba3764a8aa3cc1a7234151de3b885c69ef707c47bd5475897a42529d0c58d01824e82a39c57703b951c681185b0a8df16642bc546d9f8640faa35c17b072a4272512c59b144951a60fb8547068a05ac7328198a8cf022c0cf485b90b621caa13c17b03ce3c44a138fae9a7334e42da4f2f81b2043479781e4a87b0364354943ca8cb05c49e283330339518e048819ea8c303d48e8545f8a5210fa900c47d240150de0bd94369443183c51053638c324d8a982c5f926094b2e0da871f07320db28c9c39b020a1da42b98577096214ac0f251058ed64b2a841c3471cd7025c73540d79d1e199c06b828294bf09e413b82130452119a3fed19314bd1f06105820906e1074e3e081d28fe31c24364833d058a1fc42a78fbf1fb6225428690828fe30d543f891050ff9517653182c514dd0cb6481832d1189516e0258a58a8b3012c4cd54578c2e299656282bb139d297e52f8a64a3271b243678a90a3070dd45374a5f8d8e297a02ec17d00b90a2e1458d229a6b174c8c1428b9a6a0a2c65a517fa68a424a852d0a513bd2d360bc8b4ca14b1b1c8bf4d779aee464c8528db49aef35ec6c782891aed410e363903720863edaa2ac1b303b9514e069859b1c5541361c582dc9c8f05d40d38e469bef388c37a8e189b03120c0694d179bee345a174c2e905ca0bbc6c042e99b060ba46f14df7a09a37daa28c38d10e9513e19a8eda9fff16247ff544d83ce40e2a25c1eb17f951261329286a88f06540c1852e9cf7022c0b382131cf54f562c993d4a88b0ed469d5443a86a0dbaa20c0c50cf633a2473c70f07060b144738f70a27f160c89f41a38e12068a78ac53b1e2950fe3818f5386723d4a848d0910be150f62668be4a86f07ac2a39437260d50ee1be8c3ca873203c7bf543788ba077a7b9cf731eff0ce47bf4f739ee62032400c7091001406e29d901aa40f05f40418e6a9de73e8c7795143a2861da222ac53907e61152732c5911cca41ca3e2c4b7240e1f14429512d878644b2a1ac38905054cfe99f85071e7a12242a090be88bf117c20b83d297fb151c2e444c9893613221a7cd51069e34da033c60f17f90196033823100ca14baa19cd271a7608d46984d159a2a343c6c982eb1b013456a198d1505d23472a19c2f305ce37a2a18c60505e600c40fe542f800e0872a16c1f5227950ae2a48eaf0042020c21f5429872621d2818c17b034240c4a13c12f284b06c40ee542383ee44f2058c82d1d16069c0584b058b1a4e6c5ec8151079a2c140de441189aa1042a10c17d03ce03bc0ee43d9812615242cb83d90f9e13649fc843f02c63abc0649096a6a706649a9868c82b3051c0ac4da18472092c6d0541f9946106c705541d87fe110a986c3071c4d4afe30586e4a4b70014008816f257d48860a481baa22f14dc88b46d18da24882912c205040e0d241384079a4d201e25c6c58d0b1e2e3276ec53b1db9475677088550b69472e29d90869f1f07cc0498f8e9ce707bc73950ed898a030c8798d39a44a048a692cd391a4942ce1cc81b52166394c29691ca923b17e420d807924b60f4a253c39310ea2c543a691d51246129a452ce631e61129e253851903d205ec1c981df0aca472443a88a508ba43b40068bb502dd229638481e902f60e4c0ef856510ea0ccc45286c7261a2ed448e530d9422129c19983490726163c0f4817b03be069476691c90a7616cc42a88571dc2211c0e086fd02a2505c87892bf011a0082253c39310ea2c543a691d5094e4c3481a44a783d205ec1c981df0aee1da42b885651d9a47242d68543260614bc25389231d5d47565878f4b162d11760d0819d00b200e48ea421f840a117410f541b80765066307821ea82f2abc3218b009903030c64051a982f607a48d453038a8605a4981541382f646b29fdc1af02ea0e040e9507f8b16030483f9170a6c70c3c9b153f1809a008c0858074a7d317d4310841d0c894f8e2fc885d07a620543e852d9897e4b62885cfe902ae20fc3dc81bc9a9f442c6a753ad8e3e16ac9d6532ba6560a0a726c1b50e3e39347a14fdd8a863f729bcc54126f14f763dc88a11da94f4e3378282a77b37a46c982e11bed4af625f92bca7730c746f353b3841e349a9cbc58f1dc23be47988f2102a24fa28f7c5430b2e47bc79f53298ede071a993c6670cc60db2992c30b266944c66bc8d850482))))) (q (q (q (ReplayFast.packedGroup 6 0x22c6381914e8e6323044b183cb09de49ac398893f128652dc2a488bf190224ea398c3cb09de49ac460857b0f8a258c39888b11e1a238a458c963096e0f2c277926b0a3614642d785ad07920ce41be83951ea2511c0f3854909c237ea398c3cb09de49ac29d896111ee112c25b933710aa20a42a48731018a11a21fbc5eb0bb21b8c2d7877712aa22c44b6898726d223dc0bd8d6b07ee079c46748c18f8a16b4a7047c58f8a1c7c7d6857b0a760f1c2d98857108e23044ab88df11e620cc9c294b911ad255e38f8fad0af614ec2d988c110ae211c3e2800d003e006c00a88df11e64f7c3c248c192ae1c7c7d6857b0a7616cc42f880f0f8a467489688c1127e2ed44a148c18672513497e89df176a23028cec7c5073206d44b1895302f65134465c1e501b2232a896c71f1f5a15ec29d85b3210b215471dcef91dc24eba4abc71f1f5a15ec29d85b310be1e9c42b88470f8a0e640da85af12c6255c4a9817b289a42148b981e5117e054419980d925ae12fc28c80bf033e01ac09049578e3e3eb43e2857b0a7616cc42b8847073206d44b1817b289a079406c93df1197232c25f947a8f8b0f2c277926b12be0e649f789630a764cdc429882d096e0f2c277926b0b5e03647b4919d0d1e3d0c28c852d1c76255c1e383c90f8a04c4096843e8f8b13943e250db8692436a833c38d0ede0ee2797c2d91f7131e60fc91a491fb095c1288c788e57217c3d381208e0f52048e843f78a6612fc2da885f101e215477c8e6710a620b427c90670e5a1cac01985590aaa1c1c38285ff11fa3cbc929849f07ee44b2287c1510a1d533e3428d4e985b0d149264bc189ee346a540c1511cc5073e0e788ee8f8b15241e383c9087a10fc04b8c2c8f8716aca6741cf9782160c4b181cf0a761f14a6b88ad1e6a16c490884b315021f0aa6bd19f120e50a47b889828f8b258c5e0897b0f8a257ca6b897a8f8b14ec1e393370f8a2152a6bcbb50e1a25a28cfc53b227d2f064b881cf0bd61764477923112f653045e086e3206e22547848f71130607dc8cf4c35850e07123e2cef91dc2160c0d4870922e21f1439784651869533ea1494dca99b0e4c90b491392ae190c489536992da1b1c4c34bc192d21b1c4bd47c3897e231a0d5cbc10355073e4a794e3039e1f0c5db8970a177079c0bd90ba9f8b112c4ae4f2183ce05ec7d947c3839e253c4b194e51e4223bc0d487c311863f142d088cf299a1c3c94e936911813f161a694cf20de232a5e0cfc522e51f0e4b888ef06723d744c187c3120e06a41a6800d0036533c0f5897b208e1c245e0895ea7b74f6ca6b889aa9cf39dc1d654d7908e4e12790c8ef12d25394a6b8971078e0d4c5ec81510d7a3c844bd54d7839e253ca728541078e16642808f370dbe1af40a894d71306539c3f394e9900e3dfaa6bd4d71eb9539e1a694cf10f62482a72c94f29c750e44774f218b1e3cc43dc88a11e41535e19e8f791249073e477894f039e535a85dc39b2175535ea1c8970a013079c85d41cf929e073c1a689570a7a533ca60897b201225a23e1cf8711dd073e4a7896313064a7445687c329ae241ca4381cea9af169ca6b54e182f617820e7c1cf118d537e07088cea9bb1c4ca4e54db9b8a37741448e1ea87350e44394bb58b2e2ed2a6cc267056d535e0bd94d58a8e1782a69c6c7128553461a9918d17b140ae3968ef92055533e2d585950e261dac807949ca99b0f1c00683cb0036164c26b80cd091d1ec605f87b0a11314cc84448f99256249c7b088f8a77b08c415742e985d24ef2888c3f32221532e1c792169eab0cd47aa4bc18212168422d844b0b1a468406080cf0f5e2f0440154c9835e3c6aa63c7191f591a8e8b986c70d462212a62c5430a013eb62d681b51f59530e29d9084a98316445da54bf817e32daa5cc6bd28f3150ca5c541b84da506a861cee128f11a6e0d390c3223d109e29c84268d33279c54e80e11735173e34c85cf0d3551862cc8f368b83164c2e05325826e034a925c5950b8148f630c923ca36b0a841dc50a184d24c927ddc10d1a1122ae2d0844b100652ca418c3450f15207e83c86c721411e2e0b58fba8b0b3b848b845118b4212d41f984eb0b0a0f3c3c588410a2220a440f883111553fce185924b04393e168008ff29ef731ec11f8d708c630e3c0f685ad01ea51848da91ad1ef615c40d9851b0a5a01942ee863105060ad27bdc1ed01ea51848da82af056e06cc7c24f4183ba15d47a041ef83de51827b5cf7b0a363daa859d0b3259544161cb91048e831c4c3a04237846e3732a5ec33d187952ee7189439a872217aa56d4ad21e5398e06090f31cc606f2a5cc16b0a0952de0bd81e71ea152d64238ff4a967209c2354feda08e13747f654b182f603d40ee52c38e1e3d4a455d2c300d622aa0e9c0e103a54ed64208837276952be2c99422a9371354a4d530ba3fa3c2a746ce8d26153e460848f90839b069c8208ed3039952b673191a0a61b1ad498654ab8e2a3a7c75a54a98d9e1fae19b87ea85f33fa40ab82f8a41b024c7d99207033205e4906530580524c1286dc1f321b5529e6d2824d1b35529626c8492a9473b848d043e9808e0fa2a50c7c32195527e2a185ad02f646a498185e101f5527600d801f03763eb2a4dc1f517f93c7e1ba8f1e88ef010c23b54998c1a42faa4bc02500ed52560cb936ea927) (ReplayFast.packedGroup 6 0x4d445dc941d0536106c1b58acb09ee3daa357c5fd042a080c7e28287180a13c4276851d0a3e13bc31b825d0d5e1b8c39c8c508d5f080c61f8c290dea312a101c2030bfb0a54621420398a20a1c6028f9708b64564277862d253600ac7e284ed0e722ffc5dc8bd31892312c08b80232666013c3e887d5102a1e543c48e4a805708cc015823f0bfa080c804802a8bfb00ac11a8bf10056090411e81ff1f8a02e45e98c291886312461f82fd0616195c3119067184e312c61b86af0bfa13dc1e1884b1032219a101d243177100ae5ff802b040618b45f8824d187d080e01582330462016c5f8824b177100ae119905118022ee483b8287180a41442778bd304aa096401580b91886312c6148c3f05fa0a748338c27179e30dc1018147013601341e184f70efe204c433507786162ee412a8c28a0cf15b4276855f21ae1eb4217849289df082427884ef0cce18542f850518c5a414412c8c3ea0a32ee42e98233251d40ee12092749f8b3f147da5009846a2fc27e2c287180a0a8c7e24e4b80ea392c61b4fc59f8a0bf41438c05053e309c618832317fd3f166148287180a0a7c1438c0505462ffc18f8c309f6b0a445f84fad8cc23dde30887390d093dae1828c4a9ea324f401047938f2601ca77dc31d17fd3b3e3078f769ccb10943224e5b89da13cc290851302de067a726c26b2831224627684f31121392e20587ac9b6b189c6da4c978836325a6fdc39506e136d627884ef0c1244ba6d2c04d022201d26cfc03709de13cc05290e88a2b144c28a4d9b8c4649fca0386969ae71f543d080e6851f375c668828f1b6935be74c93631e6d35b62638b769a2f152404b8efa85df345c8c88d0f05de3472669cb490986273a1b0c60b0dd10d7e1b0835e9967008c08c8074995b32b4669428b99660a2a6b5c1b522553526587820f15ad03b638f80ec99ef0e647264cb183da481264bc02927c52476014891c9923131483f4bbb8b0e2eea646c023252d1f0ea2887c282bb180c0ae493d810224f2643c53f1cc9117e2ff845e8aff15fc84449638c0e258a641c1f11ed532063308f3a98af1ac495f4b8d8b062e32025c72700952ef65de81ce984b00ec8504459816a11625eecbdd039d2f9e2b093a28e53162c394426f84de4b8a5ddc537234d2ede2a1912287c3165c1f049198a7a24621f3d36b07cd25b60dc930e92d714dc5dd49658b224e524b1c03507ad2586139819104e9256e8b090ca92b3069c9eb40e982f644cc0744957806e441a4a9c0370152315a493c04506120862490c04307de12248f3912087c70a4c14a8cb08493165c1f1424384860924725825704aa321a124c2431906366c12c8da48487090c124823f0482325a124c243191a091c6e64243847a09141218c90846f092411b9131047a09146be42499242529c12482511b3d24866b78d6d04ae35ca11bc235047608da375c5d50dd5246e25b89dc91f317942ea82df0dd1231e10d82190baa001c141485b8a9202340cd48038bae41423d2c6a923251e8e1cd86a9020a46ec8c9875522851cc6354817b073604148c981e50a5241da372c16f004205f463e40bd8b1202f40aa81be8ad30ae442d43bb868e518a0e7c1cf11de0eec7c3894e8777073c47787a512c61b9449383bb0ad207cc0d387310a761e8c93089868f47069c0f9873126e6072447c887310aa3b841e38a011fa21c0c3d188c712d91cc69b985a112e625dc490858f0e064a4c36489651daa2f9c5da88951f8a200a1ddc9270dca073c47781a70f4a258c0ba83bb123645dca6f91ca87771cc43d28345124e1b940f983890ee60eea493c731071a15a4616856903e623bc493887310ae211c42a8ee110a63a2c2c1853b039e069c3d283c70bd6007c9b982d920be254c61285431f6a14124a9cd4906361bea463c5431cb515a64778927039e258c43988531d16069c2b488c6926f1af4363947913bd249e3728970923725cc7b089768dcb17ac3d285d912361b941e386e306a60c3439881cf11de069c833897b1ec2260a48dc7a512f6258c0e7891b126e1b1c00a81c900362edc08381f719ee0384463491b878e2f640e788ef034e1e9439885eb003e07dc48d896b1ec225b41c6931926423cba48dc8ef0e62258c0e787a50b4213ac29b891b07e6254c0ba8841108620dc3df8fe9203e249c990898692a71b1c0fb8d5c923714dc0d389592076246c9908f6112b524de1e38bd912d1238e29b84eb0b420fcc9da48d78a8e492a465c33d2809230e918894e8f4b23bc0e78f87129e073c1fb91770e6251444c143f7a46225c20e7c9070b5a05ec1fb94d5120e1cc47a781cf07ee25dc48387312506251c0bd8963079613bc0f388eb1186232c4b9926b12ba12e40608395213a036415e81230f4a202c43e48cb839e241c3989283128e0fdca1f897687ef241c39881cf07323b3c4b841cf920e0fdc0e79283126d230618183050a0d0fde1fb89068f8b05ec80443f787ee1cc60e7893687ef0fdc3e285ad02f6150c2f0459d8b32531a1fbc59d07ee3eb438094c71ea6250c8a789528b3b0fdc7d68701298e1f144c393691f550fde460857b0f8a06d42d789630e62167422d83f711ae232ca1f88f29197146c465943f12d5232e43988551df206d44718395296e232a471c6c7207d235e4b181b50f8a15ec39885af0b3a116c1fb894312a6)) (q (ReplayFast.packedGroup 6 0x2a8c1fa8aab0a8e07dc363881f15662c243b785930b922a9c471813d23423b4c88f48e3a34a135455288e315510fd65588a4f154206bc1fa8f6115650fd62c88a4f1f0e2c2455142f994b60be452889ff1f0e2ad40fb858f066e1b241fa932923662ada1fad34307ea2afa17cceff13d63bfc19b86c9058a0be452a85910352163c80c880114ba0dd45848a529327264c55649a39346283452dcabd2332296a4d1ca4f15623c5c550499395b24cec52b413d934626a44d08eff132500f62ba85650196133c07b848f007a04f27b9c44f204d3dae1a4921f03313c9e2c193d727c251ec0d28f2696b3215c42388551cce14e48728b589e4f0364831472b8e56451a792c85521e50b2e0fc82ca9dfb1c7c1b84ef5a3fa08621d1cebd07453b9e2c190231c6139367158eca9c971a0424a4dfd8b324df26f2c34728cd36a63be8e529ad7163c83a4bd997b23b9c9cd4d2d9df2211439684490d7a12543d68318997b0e646b54c719a7a31c408b8cbc97db174c5f64d1d80464e025b4c597092d29fe2ca92c694f3165c82a49f9839e476435549f3809e217420e80250c691fae2c191d503791ede91d8ca28eff1b8479e4751866e4dd238ec71b0e3a3c8c8ef434f8352163c696903683bf0d3c6a241d99c06489c6f541ab83b21d440ef81ab0e021dfc7e8877f0ac62c240d4871b0e261edc50b89f28eff158c5848b0f03521c4c3bf87ea93e73f1c5ce47eba6e240d23dbc58f02a23f0a16bc2d71bd506ae3a881d903be06ac4f98af90eae163c38d87130e3e15dc2b187eb11261b247e09293113e1edc7988151142e1b9c53c940f1c011fae0d4858f0e02158c4fc87ea94171c4c3be47eb95f61fac81a8af68fd71fac7e88b6490ef21dc17449f38e261d440ec81df0352163c0d5871b0ac62be44f989f9942e05440e087b911423f024f9cafb2235077e0d5871f1646076438f91fb13e6077c59c477f8efe21ca3a8c1d90e3e27e43a88a0b1432283629d86c9209643e23a8ca0d13f2283c3a88f1703b128363a88eff03b11d462bb8751299a27e40ec89ed233627d24fcc75113e7158c584475183b206ac38f8577142a28344f9875713f23bfc4f8875120b527ce0d58a0d03b21b2438f87130e36158c4f99359142e446a4fcd19b144d27ce0d58a0d0e3e3c9450a4877831234520efc6c9279d07663898a4b0aee27cca6689f3073607640d587130e3e2c944f982c50e360b5c0bd85770ac6077c43b83370312378a4f9c71313f206ac0ec8a7f13e61c7c59287011df927ce389871f0e022da43b789f296d31c4c38f87010ac6508c4f94a7f8e26158c53f8a9716131dbca1149f98e2627e454d4a718c1a182c79b49f983b245bc38d87130e3e1c042b181a720823ffc0a88a171c9527ce59d8efd152d21de50b8b6902ae1b9c57d8d1c8fff04cc1de47a38b0621da0ecc713162906ae38981ab03b22c520d5c7a31ee627e42bb89f30eae416c0f581d9141e163c0d4837506723dfc0d58da9100e2c240ca87fe8f4715dc4fc87a3039e05ec4f9875720b607ac0f3856303b21c7c38d87130e0224545058ae7135a2b8c2c792d910aa3be439686c715ca285c0b4816321cd27ce0ec89f90e3e0e6c4f98e0294d70dd47014a4183d644f23bfc77f10a927e638f81d913f2282c77b89ec93f33e1c53149f386ea2ba23bfc5430ffd07664fc81d90efe1c4c38d87010ac60cf497f86c9074e201c77c8fbf0b0e163c6d48189032a3b044f94a1d9f5e066a4fcc1d913f235424f9c9f303d63eac5204a178a863b020ecc3730e3e1c6c16b8f1f03b20dec38f857714de0dcc449c17b03d6077a0ecc3730aee28740ec875582f607920ecc335142e224c50e8a710e3e1c6c16b87130ac607641118de514d5076619a8a171126287453881d90e261c6c2b185ab1bfa1d549768ec10312058c0b48da3040e03ea6fec7130e36158c7938ec094e30dcc2bb905a94d7378c1918da2943b0dec38f877f0e023f44536489386f61dfc38f889313de29ac38085371de9224e1b9857720b61dfc38f870103d6287444992931431287638f87011bf9285e19a871f0e360b5c1b985770a3628740ef8a17064606546f14a178a3615dc1b98a1d03be079438f877f0a8614643808a710b7a393450c8893142d3936298926d1bfb3f445994a718ece0aac6d84a1d8e3e1dfc1bd85430a621c044f78ef514d51ffe2c787010ac63b8477c81c120521cb23bfca1d0e3e1c4c3bf837b06ea29c23bfc7ff143a1dfc77687130e3e1c046fe8efd167537f644c87130e3e1c046fe8e4b9dfa2cda6fecdfd0a8e0cf438d87130ac63b040c48da89bfb158c6a8875722791dfe389833d0efe3bb454b85470e361c7c2b18a7105ae0b14a548d451bca2a423bfc7130e3e29c438d82d70efd37960c48ec09b5337b43ab8df8993318548f04c49a55e1a2250ec39b0e3e1c6c16b8f1f0e3e1c4c59f49f98eae357a3ffc71f0e261c6c50e82d706ea0b146f287ff073627e25dcc7f910091ffe389871f143a0b141ba8701035e0d54a5087fe959736a46e78235048208fc6c38dfd193200ec7264867812209e23c4c4d521191dfe1628de28d5f0e54873452386321ce4291402b80563ed2101c05126f500ae101802b1f8a0a1c60285710ade13b428e851f0a261abc2fe8e9117a630fc30a84ef186e087431b80070076) (ReplayFast.packedGroup 6 0x2fc521502f9486405484188790b264c6481750a18b1e256436493dca10707dc80a502f974240b68228ba290f321e459a4b099bea0a4c6c14879961240542c98f650a8e07dc4ef85c31486259c4b48ba3099a2e5443c8a8f02f640645858ed929960d1422e4b09a02a164c584501588b62f7c5ce4f31a35a277a76cc38f260d34b66ee83b31b9d2f7e0708a42886b472407d81e281c3038421a943916cd1c462a98711209205dc1fc88408e5f02fc15e8ed8886b03845c4902d202a05ec0f4839303c653342ba8565285206a42c1859f17421c24439919b1f5621542538ee11df20d148b88f310e5e35345ef80b902a219d437a81991a5a125421a8d56a02b038443988531d164052816c0e120262e8a601c09318052a468658a90a02b432c5474ed583524f5a6a8c3b51aa1038652180e1166903ae0bd8ecd210502de0648453037203ac05b40e181c23b5480a4fe1868e084c7f050158b5e2a3c7a794b7072a52044ef80d9020a2d9ca3d84bf17293f8604582709a870af46a14f998aae4f5a77ac33d07593b560708f4516cd03860708b889d1b12c40e740e1a5063a34547817507123b541a2924d13be472c06c80e117463bbc5ca4ed59746313476a4eef889e1aa486091509dab2e845068b0a9d1b4a0c3208a8e9adf4a0c5474d258192405263bc1ed263930cea228ddc971f02fc0de4919812e09e2417c70901411b962ca94768c670d147f0455b893e2b6a284ce151b1a0a5c673449f8cf64f6219fce8d0c661bca165c2cb03f24f44a34855b03f214fc0e3868d26522ef49e88c77059651a487490e5067e127c1998b17155e2c545318b010c861c0c29e83872039127e0fc93d10a7e164416594690dca31dc417833f1a4a2aba19fc1f926520b2c63b93d105be20bc2848b85093e246456e833f0c8637ca48cc2df0ab5127e24f81f92652164428482cb27a231dc16f90a10a7e2e4416f83490dca246456e455b83f24f4463b82cb105e0d244338e9929a1142624f81f927a21a3426a850916f214f409e8a3c8a13127c0fc93d10a7e0b2c0e3868d177a31dc16f90e90ab6162c2258b8f0a7a0cdc2844b8f83f24f44165849f0ab6162c3648703066e40b22adcb770a7a0cdc8178a368a1328bc36487030b4640bc76a8509113e156c87281a71509246633d820f1b1d20be2c8853f221e29c45ec46e5a3fa35bc99a93fe893f07e42c893d10a7e31dc16593290d1a12cc26a90dd167e0b7c8748bbd17562e0c5c78b9907e6112c777868f071220bc24f80d9056a09f4372865115b63bd432193f28dcb436c1a4905102f205a4372482f83f231dc9e88b8321ba2cfc417884712322b6c1a48c329ddf112c1f9853d0b463bbc7cc882f0aa6211c421891902e2436c56d50dd83f231dc1a68a4b03f231dc99490dd167d43a62ed937717b1439607483b12061437680c8baaa14314fc99e8be917b1426e2a381eb02f6066a846c593092d3a86104820b1d4142262d682d905aa42e435c92a2a0ff0b6468a50778416081468a507581e6113c8044dfb8e3237ea833cd2b2425418e6c98ddb052233b282ec4ed23ca50427e2cfc51b151ac635886f2a0ab2f6c157505183e60d2486e504ba3123c2c3a15037a4820d0c89d502784823f42811c2312013001400780d49fff013c31091c29fa31f8493a4fc79bba301e6038dc48b9b173434b4fc59b7a0a146e94fc39a4e3ed669b82851a753bfe6e2938b1bb912a61e483cb0952073a769c26b25513ace6e58cdf052a37d274dc2cd1d3539a60548ec327a61d1a6e6c0a9157d370605482829b0b1c542f84141815e05026bec0a928691c562cc87150daa1d1266bcd99050a367200cc019255923962d088e498c7376c67682871b85317662e8241047e318a62ecc5d04b2332a662cc5f198a091c66b4ccd999a372a6a0c62d056d333668982e31b91301e1438cee97973054603828717950a3e1478ccd1a820a1c6744d419b82333614a8289199934ae00b800901a932fe276946e996b002c00e816e981702a49584bb981f60782569c54315552b0e3e9928a957f00dc06a43e3957e0f8c6958291197d2afe6918d4119692af60958d80956f04140e74ab38ee2468a555c5991eda4c2ca304aa98b32141a553c03b04be0862552d30b1e6d29562c18a54954700240a68eb295433e7c3d74a5d802e00240664a5ba39e1eba52ad16d0385294e003921a94a30a546054a4f8baa175c82e8282865706bc19590ca93ff186489c49fd84c23dba4f5c03b0431268e1078a56932704740888caa92b70e0c40f490f8ba6426a486c30b245d238e1c6864d0f1a1bc488146a58d4a1bc48a8489582d6066238dc71b0d621da2170cd4d1a8a0b8417282e31aba349c9b18d0a90030d9c8db836c8b93353469382ed1a15169629d90f887eb485c2b28a4085f307cc0438198858705f473441a38e32119a0aac155049e09546be41559b9a092c6c2413d866e40ba029c05314b102861ba8f0f17723902029cabb0e4e072478b8a03027a3e1c561890d121e0e040298ad302d6256c35e90cb0f7a1fec0d182c3068a0c52029c58f070206bc38481750b4a13ac29b86c7208640dc815880102aa054c44a889f05923a2c3fc9119108220f49fd83570cbe0284029861f09f217e4824413d827a268c4c9413d85f2293c55889fd154206bc7c381750702))) (q (q (ReplayFast.packedGroup 6 0x2a3453191c307e61b2444188851ad620b477c8151279a4e6c50b849d0d1e1c6a8e1ca63150a14f441951bb8696194c9aa4fbf9c564f02286c37f25f630f428683a687530df419c93f507513bd640385592945366e24d8d9a880307ac2008ef49f3b0dfc19e94bd1c824fac286c151101214349cd88471f39100620081eb1f0e50fc54e440183d6100477acf87153510060f581f529823e1c4cd84010106223e8dd8a6e810716447ee86bd02d63e1c481882f0a7a020c542482f86724e14447880f25f910067c381eb14c610044178a6e88033e1c0f58fbf0a7a2a1453181f51336470c20086c9067205440c381891ad6201c77a811d1929470e7c381eb1f7e14f45428339080206246f84fbf9f0e07ac53186c903ea266c19c858f0b224e147ed9061110a29bc33a8ee11df235ac7df81510ab24e6c50b91a103861bbc35a8ee9151202e47cd85bf21d5020e3e7808288b32674a2789b681070e5c2c893f902d60d4c7ee86d90dc2336438f853f236e3c8c21880831cba3a8c22c51b78d4a0e5c8a785f10a5a09fc0cf830106cd10062c893f92982169c9cd8a1726ee1bbc35a8401236d46ee9cb94e8a3733db4a6851b79d463e6a8d9c15120e546be1cd871c88b3164427685a70af211641b651ada1761dd27cdc71f1f35469e538864a849305b4124519d8e723cda84ac1e702f63c4463e854302d63f7450e830120c940be81792fc8897112c84a4a1d82f6079c7888a1c9d7b156475e51979e921da28c9c17b03ce38ca38ec71d23ad46464da89e7230740644e0508da0322cfa72ace551d4642328c0c1f5271939be35e8e6ea2df09fc8b75095896a42528b8cfaf112d05a60b48248a2df0d9c8dc836ca2db411458951619e8e453e7919150a183430459d5131836a0e54898514382a244f61ba80a127da3902731d0f31cc652b4716885502a215641e68ef927861cb2716c0c11c5a43ca898c7c121cd42467389090a25f058c0b480fa87bf0f7c282512d8aca06949fb512b83ce52c2891c4ab039d39267b68e488a1f1994342411f8a1e047a1d4c2bd075144860e791dca23b0d1c04890d2a23315942bb8bfa9e0f3c1c189510f854237fa4ecc0c513b143de2b881e4a1cb4b6c6e8447388e6034a4dfc9b3203226fa7fbcfd716713c1e7fb83108ddb133437643a986fa0ea439788050ab23c1a86ec10528d5430e07d946aa1834064588509f91ca229a841c207040a09c227ed18109f9407e6fa83a11bfd3a162d1901f02ea3a1281cc33528750f961f2848c9017079c6af412583d6151c1cd88930aca170c259930701b21cc40e787a5286e059c199909b075a01ac092880aa05f38ec403502d83d640e21ddc5190a5a0eea779c59b0e2649443a387450cfe4dfc77946d78dae3d1a80ac5191a15379670183a11bf1342e0b38de48f4b0e6c3d291c9039e2ee23d2c39b0f4a041429681e29417342c6a984f71ab91d9e3b38a0b0ed1404e1cc8e5286e30e640da8370816312e40584d2f9a5e34fc1238c6a9f9b11cc24085789f0300440bc911c9e471aa40e78f229ed338f48c14de3849e35ea6d1cde31b460c8c6f64eb99b96373c18f8d9c9cbf054484f4e2f8aca077256cc05315b12f7e0ab91c6974703dc7174b9581ee3ae25beca410aca224a5b1d1691dc253a259ac3bf151f2d9c5b18b7d151e216459a8b9525862e8a5cac3bf16ce2d8c5be8a8f10b22cd40f58f8096fb0efc7c38b6696c70efc5b38b9d17be160c439845b10a6215442f882d10521e9c7e68a8f20262e8c80d8b35296e51ac4ef80d9020a13140608121172a139472f806b1ed24e741e68b7d07e22d8a809c3bf173a2f7c7e68a8f02f62d9c439885f101e215477090bb13be13147934fcd96ce3d145ce4f5b872e1dac729937f1eb53e2604881f50a8e05ec07a909b21a6077409d83470362484a798c0ef00d135be87b827899830e643834c918a9a4f5a372c6bd2569023e04780850345170677485190b810efe1df8a428c6709647f843bf877e4a0c54786e50c6633046488b88998318cc37281f3034e2e242c68cc10b6a215477081c3018a2e22660c4b7198240bc5ca4cc189822df2648c9df21e6430c42a4ba18ee646ba319c63324622e725cfc34516ff0e2492649698a7a04f2319c63317420efc9418d6e92cf05f40d046338c662e743b78f89077d18ce0fb8b9c85f3059c17c43bf877e18cca148ba324622e748098b348c672cd41df86e517122dfc4b489671e962e8c2a381a902f6163480c8f711616229c1a286331dc2493c4ef81511f992dfe5ce8b3517420efc0bd86e5171214ec6488f3087eb0e3c1fa4a9194b645c21dfc3bf152248c459a8a8f1e322e72548c3bf0dca2a3c59a8ba10e9a4d045c48ba10b1a4c7c4538ef9232d0efe6608ba115222cd40fb8a8f17461dbc1c883bf068a4c5a548c6e515222e844ef8b89166a03048b88ee110aa43cc5ce4a918dca2e242c681f3202a40bc8168b7f173e2cdc2608a90a05b07cc8168b34a05f024c9af502d973a2e8c1c8903517d64dc280acb951712163480a902d173e2cdc548c5b510a63a2c548502d966a2e7478b8a8ea02b12dc5ce40b18182163422580b1296535be8168a8e998331345d14ab3a626139243cc5730aea0daa14cc2bb05311b9643c8d6f202a420c43c8593205e1c643b88ab30dca1d1c4ef84831982) (ReplayFast.packedGroup 6 0xf3496284948d471274092839f0d4621ec45d906f14e522ee89587750aca50b243dc6a303de2a72351c99f10b20ce435189c4905f0ce49d241259f0e04923d9c45311c104963d9882f1536028409282bf07361cc40f59307039e47240808adb162a25e4075412581422c544bc8124905f12743638537105d20ae19c94e68f6b164c3ba8a408f670e7c3ba8a9d0c1b07ac6af45539c5e2902286c9e91f82271224ec0131669028619e801323622cd2009c50d014212740098f7925862ba2286cf870142004c7bc832985ee403c53142f78ed62c5a050c0a11f3a0bdc2c890030652028424e918289a322ec45c84348653028424e801327520bdc084853f0b2213b42d38a6f148207ac3469047258e12cc5958329165d0bde17b80a1275212742c88a6f02f607ac81c930323650bde05093a90e9a168c19e849d002614fc2c881690a1a29bc464893502f607ac29e93d5165e0fcc21a83731e02390461e855310120544421884705ed0286a27849d002614fc2c880a10c1a400c3d989971efe201440487ef108e13423d9c59120064fe47bc8a4103d61dac46788cd02f60e7c96a8163225e07740d98eaf004224f41a592068c1b028400985910c1a1d04a16899a8c1b1ed4050849d002614fc2c88a4102f607ac3b5868d26061bc44c1897f17222d045c294270ba241cc788858d035214f482c81510042004c7bc839f0696478c11480b90c1a071435e90fb0f651ed605080130b223d94378c9e713361dac52044d1867a0dd489e8e3902a20bde85193c48143004c2c880a105ee29fc37884d08e831dac54e42f78026028417b849d0a7e16443a08a8d151229bc2c680c1097245a458287b30f6a1af43f4882b27420f34280815110f51d06084853f0b2213b42d38a4103d61dac3468b91173612cc194c0c1160a1ccc7df8cb685ef3944378904681430cf424e80131ef214fc2c880a112ae25645448a8514de2a742c680c10ed61c4c7be874122d22edc3d787b328ba1af43f787e9108e0dd419482f721c6088c106896114b12566009849d0b2229040bd81eb0ed64c0c5a0914320e5255e91c93d50de31dac0f58a9c8143004c08480a10de2138c54e89258ed6235a378c1eb09c61a32050c013039e028429f8591153a240c3b587131d0e3a7c36a8f230ec21bc471f874681431274009859114821dac5a081a906ea02842a6872e8a1b14fc1e381cf17ba518439c9238893b3e1c00989250b22400c28688591ef2298c4cd8a8912ae12748864957802621644838958924b24940098f79073e255ca43944f1369255e42c80131ef214fc2c889651352255a492c85900263de449283a912ad26a61be8a63135240a481c492580263de44b2944f124a248c8824965802621644818907220925664ac8a9c8a1b0ce47b2885912ca0ea4286899a9353298c5428e410a7a39da4b2c339002614fc42c8f7912ae1dac91c81cf1db62566481910492af2c5ca278a9c9113437c44448c9970a3d74594460d8a7e164479b8bd91d32183413a40e983ce03a245bcff304311a5e3118696884315d4210488f83ce4472339c7230ce522362cd8e4a911704a48834825848e4fa21b8c71f06e10be61a282f8824f049c4ab481d860a4c5222fc02908bd05a62a181688fe3420c52f47bf83d2527a07ed11d01f91d6e841934c8e37116c7c8458b8b164e3a382c3471cf5119e99684668dff161c85b40318062523233cc3c7241919de2938b4c8ba3079c81845a989523972210c56d17cd10062fd9266865b52ac3a141df8b52289205dc58f12b1020e0fc8fec802710041cf8013010601ec19c8a9b002602ec041c01301061004a2c40138802071c1cf91ad010610042c8817b2606071c1cf8775002623243d24013880253041cf81c70eea004c0ef80830b2205ec981832d06ea1fc4210445986ea1fc2210c8b70f490cb645c87a483bf0ce41cf81df10b20cb4a438a9a865b020c200859108b226747ee816b1e560dec71e81750d7a1efc42387f3270a1be4197853d0482275c96689a88177460420093d10106163c38d804b0d1a12cc2c8853f15122a3454285a107e614f405d85d11fba05aca2d86530d7a321c0cd8ff9205605c44468553103902ee0258a850a7a2404482858f073e470c5318885111622343648ee10fce3be441290610e5a19e433b85590aa61c1440e817102e605dc719815105f60714016846501761bfc21041df8802077c9e8808310b21c6c1cf81c70eea53042c8853f065a1d6c7ee816b0dc21b6464391b68eb710049e8804b150a460454680830e362a241cf91bb2386298c0488883110a1b244168d6b0896054406c89650275077e200808310b2077a38dc04b1eca266a0efc04b1335020e04194c1073e10040e387750212164400981de81073e1c0418a9a83a714f40e9449d9dea21f20f0c0c11d79020e0848401038e0e7c025808329821dd424e888f002705ac1a981c70d1a164429f85a709da05ec84d93030f1610c41a380990026017402c875b03c112762008083093a012c2c78a6314de0dd47ec449d873e10040e387750b22077e0bd930307361e94105820504124ddc0ef917923e9020e20081c7073e530442c849d01061dd224ec4010096127442c8339205e2a2224ec401073e071c3ba839710b214fc20093d5208e0e7c0e3877500961a342598591150a)) (q (ReplayFast.packedGroup 6 0xea47bc8465253a22bc40783a505722b5a232c7c506e652dc0f3817b1e22004c55c8b330572162427143a99eba004c4998ab9057213521d1c0130672108489581a50aca1f141b980f5296e079c1d48091027602e41d1846520322c3a232c0f503ce02440a1813b296e44ac2bb856502f63c44009893312622b9c8d88b330a8644cc3788aab01aa08a449e92cf090609d488087488747004c860858f0745108619c837d00263c042ac854d0e5e27821d4c0130672079c0bd8f11073e0d2c79083a9253a40644548aad296a2bfa1d4c013126624c45738c7d23622cca1d1c01320f23bac45386bd232a3b842a194151e7906f6647810b19f9047e0de811f074642ec1d4842108ca1344a1c89c089a31c4c39881cf073605ec0da946b19b21f043d986ae88cb10841d483a32176004c1cf882110e6215c42388550a7650e49c289c30d7a38ec36389bd05ee277a210d0bb10e6217c40783390c2e0eb21d4c3a3217621cc42a8e67075226d47f4943913be10844e043a980260e7c2e887b4874721cc0f2c85f101e350a08fc87310aa3b842b48583023e07941d183a903ce44ac7f192d287530d1c4398857108e14ec0bd88cf119a119419c81b5072a336437e90e70c72022c8ae43a393561f14a1c8e5883cb07944398857108e134423283a30751134629d94b7119a26e419c8edf21f2277c35e87648747402c77641e590e6215477c85830e82134208fc87310be1e9c40788551dc2160c0bd8f27057a4f5c9f084bf098e0eb40d283730666079406c8105023e15245bd41bd837a0e8c85d801313c10e8e0de876310163de459a8589100e0af405f801306722ce40d483750745201e40582bd017e42ec40348218e62073c0bd8cd90e3e4b5c80a913090170af4009839f0efa37723b1c1bd03560af405f90bb0b5a004c3b1880b166a16248858b6315cd202e2a1850d19a11d8e00980bf0ec6108459a910b161d1d8e0d5839b217616b41cf877d0ec61464677850d232a446a404d12b036203d40f3817b1e22223c07185171ea1201e2d681b528d60e5438c836d06d60a7475c8c1119a20c040698eb11fbd1fd60da86ae8f6b0e6c39890bb10e6215c42388551cce20a4770853b28724e1435e87f50f6a26b441989c28feb1fd457586c715c91fd67f48833166d1ed60e7858302f6150c89681e50f6a283448a8ae3225e141479f83cd27422b823dac543039e24e4598912f0a0a3cfc1e693a116591ece80a8cf688430e540da871f0f821a9486e81cf28d616b427685430b3244bc3b28dfd0af21b5484884208ef3059c9b04765a1ba073ca3585430b3244bc79e4741a96e21cc42b88470a761d943bc874113721fd44f44779930a2834494476590e6215c423853b270a2c3458c896b17491d06a3590dd039e21cc42b88470a76150c8978ee51e7e14145c883cd1c5906f60098ba8823f02fc08f81bc8dff188c11394070d2913560098931212a135459946f1a2664ec2372c285050e349c89d8cb68d471bd46ea45d18efa42ca2c6c0bf13b1143606985972431138e29b83a5100e202473388470dfa18e456b85371fea25bc5c085492042024c0a8816702c213ec75790ce89ab14dc0098b3b0d8e20ba268c013073e1ddc6af84d103ce1432268c013073e1ddc40589b888cb50e44e243a9a8722bb217bc5971fb9078600387b282db163c7e040eb82da165c97240a18b1216345c440139f0e151c0f082f701d616540508013166a298c29b83a920063d940fa8a851512170c1e784b309aa2a341f9833908ca4b4c1a383e91bdd11965428a590ca64b047fa43a983c20bdc1d4899a8653054484d42f785ee3d940758bbd08221654739885900262cd40f585470b8611941948b2916f22ddc0d4870f213e4a72232c3330682434c2e8809112210ca617b8f6501d62ef420885951ce621640098b350a6e07ac2a385c309661f147c4912b06e606940d883290e1e4a7480e88a727b2190c4728ad0865324d45978b2b15762d4450e42f790b2004c0758b350b1214dc0f5817b0a8e16540508339075227044da81a90e1e4a741bc901d114e22bc77087fb101e0d5c1d282f713aa4b1c82389dd11ca276a17bc643134e0d1c0ce815118690786075859503c250b43a08f6501d607d43bc8b9100262cd405081f50ef22ef42ca85470b861354259942d20060bdc4bf8b851736223ca1383f315ba426c321882083c303ac2ca86f103c20ca40098b3501d61dac807833908ca0afc52c83471bf1119629b80eb0dca20aa0f0c9e703c211945a0449da60e2adca1b4465865206a407585470b2a2a740f585c309660ce47bf8df1100e20241a38ee1108e2b748d08ff51722135c5c2432981d6028419441e181d6028438c81e10ed60e5c3b286a9039e0ca49968f5a83c3216454e40eb9f0e119454d8339002603ac2328859073e1d3424e85890f6a07840758465073e1d3445d89e483c33d74596887d03c23d4a24ed2c3166d1196a1f80ea824b14dc36384fc81d73e1c075839f024a2a6c85d88ba824b03ac09289e481d73e1c24e81250d461b1c2c4853701d63d9485d83390dfe4e145dd88851dc23be439685590b122a2423281c281d702844cd86c70a6e0e6c8168731260e04049ed854703d6416c2b285c30aea073c8e4930702f622e44d684d106721bfc075816710b62eec33a909b09c6) (q (ReplayFast.packedGroup 6 0x74c0d3812508de0a6441089b28533074c21a87b308dd074e09281d30b1a034c14c843509aa29841d48337077e337c2cc880b0692268c66144d5824a1634069843508de4a0c26a8ae707060e3c67044d5824a10d42c680d309a2049421a9283053211bc2cc880b20320cdc66f83490d5e2ae20e9c435024a11bc0e98999250626fa0e9c125161e11bc092843505320bec05f859b03a640641d4833714da0efc38c8543101613541a48a57041e2fcc2868cc289ab30ac2868cde83a70a642cd8435024a11bc0bd928320320ea426a83bf0692150c0b4880b1572074c357c20f198513560bd83a9066e0efc2a1816903a6337a17dc1e915290a66092846f05f620ac092843508de0a643578a96853311bc381812505f6163406984350df226645308a870cf651f419b889d0fb6337c1a48a57041e0a6217dc12508de13544d989e3074e0e1c09284d513660bec4f144d5886a049423784d50d5e20bc54b46afa506430226ac12508de135421a812505f61abc53042fb886a049423786f907520efc2cb880b05f51be621a81250d5d0bee364813d066e40fc29e889b15061fa442387cf0df2054431c82fb041e295c1a48918905716345c681a722d5202e2a186739eda2a9226ad0a110551196267844f194a125a21ac1251015074e2d6850d220e51ca092c46f08ca48c421a84d503a619cc1df80a110f6020c0928b1490f72c540fb8689160626d43dfc67b0e3519ce0fb82cb01a652fc4da41d383ee151c9ea90471eca13540d38b01136a074c58344d589aa22641df44d589aa07dc16580d3297e0b2c3df89e489ab3d943df882f13c910d691884350ce6298c94184d48ce70efc339887a886b0b2c8dc843501a61a246a7443582d210d4a608a631246532c76c81b101f510d60b481f7208e530421a887b95364a0c8464435886a25a4542443583ee05ec9419019126a10d2232c46f08ca521c00989cf105f069c410cf9f100e1ebc6484765a8da02ea3a0cce90e5b2dc433d8b5488cb11943a08b348c2f2d241e78b548b17004c05f80c51391138e6a7918f17d21f8a232c4e32712004c53e885908c9138e0f5876488df138c5d48763162e134458b82cb03ee48c42a3861713ce2eac05d858b172202ec3dc88a10f5e163c34684b305964f540e48b9b0d321b24237872c8c2f0b2c05f89e68b1719ec2c544e389c6004c5b78a992506208430b83be9043138c0098b6f153207a40bd897712ea20842cc882e88bb11740f1482180262dbc54c86afa5061aba271c82109c61d8a417d3030869138e54e923109c520863b1928315391ece1c383371042461c3d9482ba2da2c42410cd4d1bf20ecc6f6480b80262db2403c38723891f1600989ce824b1c0c09285370d8e05448159051282d1efe1c383a68f6b004c59147b39aa2380a38ac773077110d61c7843485af1c5416b4765802629f2232d23108ca1d8e0098b728e83004c9db91b115f11cbe80c8a6c8d5f532c2b281b10ad21efc1df8617218219cc4ad8ae68ce7163c0ab81248c2f2cf4a548b128ad324c44ba9019123d13562a385a702f6532c76c838f0aca15c40d8810502020b54952849d0f7e0ccc1a483bf0dce4dbc2b484d50d8e2bac5588383159515a68d883be89c7151c2d3817b29963b641c785650ae206c4082810105aa4a9424e87bf06920efc373936f09c62c6458684d489c71b3c26ace011bd20c8c6d744d187520efa232c01315f2004c80c8b2288430ec46e543bb8b1e3baa1d4c33723610e9e2c790708747337c6e582911b05047e021848c80270e8ca1c83a310e6214c7458e3d023e004c53740478b363e5a009c339074621cc42b88470a761bf41d480470026047c1d384210e320eec36b8373265a0d1c66c839f0c7211940fd809110ce1fc410a83c90796073c7918c3888cb011c9fe842087770d1c1cf877b1bf20e846ee43a987463d1419c839f00260ea496b871f073e004c08f804708420eec1d38373068e33641d1887310be203c42b88470a760eb437e8639057a1194485899d01221fc2232c87310ae211c42a8ef91dc24ebc8b980e0877714b41a3816b0f160eec0fd43a98672047c02383a7074621cc42b884710aa3be4770853b06fa0ea454f93af22e62a2c2cb8a9287bb1af43638fdd16690ea69c2837d0d7a2a7c7ee917315250e9e7c983a2808f047c02383a310e6217c4078339074e214c7458f68808f0e8c43988531d1638f41d1887310be203c43e811f14c60e8c08f83390a7621cc42b88470dfa18e49c286bd07521c6442f880f074e0dcc21088551cce3b842c18fe9166a150ca30912d078e1f045558a9d25fa266c023886687530e8c439885f101e047c19c83a706e6215c42388551dc2160c29d8013073e0ea40d592d70a321bbc37d86bd0ffa44b47cd87c105b2389c00f85051e7e1df4729871d0d520f7430d8a63246a137c68f82f31b2d10861d1887310a63a2c71e811f074615a452c43a994ce283454f43a58dae1a942cd8e3f1c9e4dfc33986dc808f1c4c1cb86a5074a16ac02343a58db61b548b785f0808f16642a184ed0122518479e80470312058c8ee8897028611f472643a38026047c19c8edb1529047e08f8f0d023e0ce421083a3074a03d40f3817b1e220d1c048888f01c6420c09d8517101203545ca81ce874b0e8c210912b0aca1f141b994b70026) (ReplayFast.packedGroup 6 0x4ccc3e887d50fa61e6c3ca87dd018e32cc160809b082e342470582a11d2209ac6f244258cce1854102862d04c210944fe942f1d2212a49a8829b0be20b3c43c8fb9091d01d608e845b091249047058233082e01d448e8e1880eb00a41198ed304c237e46d8804f00ea1e4440a83d30c06388c18e87e51bd50f5e30a820500aa116c23d84831c1633bc6038029022e199c1eb8e21054a3424026809b018e1e743cc88170f3e4c1470c862701ce126415189f887af01542418cef022e11ec7058029105e38641eb8db108c7013c11f93330faa1e5403944258c4e198430a82050556098479484cb055227e21ebc62d04c23aaa1bbcddd1c3e0ddc1eac29519dd0dde70f805719463774a6d83d71c260ddc14f82a31b620f5470c885d24c620921eace0307aa36c21bbcca307ae384c08e805508b6388432b83771d2208cc2128e190bea1074940886b10e21f4c41a933309922322212c233023a3b4c1308db126661a5c3e9849b0fba342416082a11bc90f5e651805508b611f470583771c420a7c1518db11c06325c70c83d59da60c7c6fc43779c1617fc651805508b60ddc70c8259283e4c141cec42525010dde32b80290bfe0f0c02a845b0c1e4aa489c826105be36c40ff93330c461f443eb862f10c21ea440a88510cfa0f4c1eb86950e4e1b1420c84f50b0e388c27e923d02b237aa02bcca300aa233492c8ddd1b2a092c013845b090612247098e0b023a181c20b83d31dfe206c3cb8da500ea3424027887c80ab1cbc4678ddd1136185401d80551c260e7402b821d012a264202bc7b719de0154709889d1c32226c3978e9908c6382c20a8a2c80ab227470c872f113600ec467861506ee313c62984b324ba382c2fc88a119de00bc41d840b218a0874710823304be18743228db110d621b43e9881524f2015c1ea80550a6650348a3483b8e5e0ddc2d7883a914304d4069489d91364a6c397489ba4b21ede39787b701a51fa624d8a3c8e5f1cbc44d887b119d1cbe44d8ddd1946233c4438041227649046e29247211e342439787e91c262274220892121ae0ffc45086631f2a1a22450c615040a3614345489d9d8a09847108db10cba126c34b47e98fd2034a397c0d319461fa43978e1291374964651890b1142227444d844100863f9477f489b9136233a44ec40b119e49646ee8d950496009c0958d091b4a1e3c3cb87d3109e226c70c85fb20764a0444e8efe914349644508e1319461cbe3978a2e9143242c46792590fb604ac684889b11423862485cca31bba034c4858cee922704c46af48cf919e24466778e1f052a3772485c1171321233e70f8ddd119a221c1448dc4919b37748648e1e919320ac6d848bb9946382ca0f88b9805217e4451cda523824a02450cd950bf6328c6ee824b004e507c6d2878f0f2e3bfc3e9884f20764a0444ecdb1053e388244dc6090fd922660c88d5e8873061404c843926dd10ee01b813508752086410888f898a35b2442c91b13b51a5e99994070d2d21f614e8db090f73e5c7e3480b8136043c405483f813640ec0288d72907713a409c8d5e905f096408b82871b8a008c20d85f925023ffc4388db10f2a4fc4415c29d1a11208698489da9017105423085f91d291f6e30990be8e5f107420b8e192932382a357c1291abd118e23184611c3e522c7054377948a1abc6ee837718a2315439785950e321d143a386110d0e199433381b9157e301a3dbc1331abd1abe35787b703ea46923dbcca30f6e1f6c67747ed8d0e199c77f47db8d5e1f6c3f4c1371abd1f6e72b8e1321de382c20b8a2e8f6f0ddc05c872f0b2a1c643a287470c221f8c7e346af9bba034c3578cee8f67030c51b46af9f8e496414a8f971c3d18967b68e0a80af189402b82268a2314d4288460d9802328a1bbc3770c1a29122a9c17b0aa50e7608d8115023a1aba1bbc7b30f6e0ddc1ce47b78f661cbc3db871318aa1654a4e92b50e8e18443f487db13ed1fa638e820b0412076446c47db86e628a45238a1a8f7305d47aa47b78f6628644fa8ef7144d1ece3db87b30e5e48c450c8fd714911ede397923113e91ece626872e873b27c44fd89ef06f20e721bbca2906ee0e761ce8e028e5f1a242c68e1e8df34a249808a7c8d5f34243db8cee8b1b28dc33d8a4a8ad3175c2f286848a7f16247db883f10761ee444d81c50ab2458a268c54709a1138e59086c716491356451903e86a70d4c29f859126a513460bd903288df393c3a493d31aed10d6a478d58874f1144747943510f10a6669d8cb70522349a0e9c23f1ae9049609281d3161d08364f58219008a06620e9c20d03a610d4092846f0ad20e9c199834923620a641df820f0a8613546ca83b109a2361c9a7872e874f07cc27190511e660edc1b983a7218216348c6935d15a638a41df8a53050617863678f748b1b07cc1e083b7012209c41748739053635da271c33723620efc2a18299041e360c26ad22f1c920862268c5430b5a05ec2f080e88533406455c420d83a610d4092846f053213441068ad3077e1fb41998b7e89a313442a185990e321354271924700324024695905d23ca00840548a7689ab1664941871916fe0d2454a84d50b1a0e1c6a48d868b1b0ec477f8a750e8d13561c4834902d207cc99683d90ca249646a792550e72244c28180b702c645c214cc125086a074c0f98ba083a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30441488bc88c470294857460d805630422ffd13b2296490227eccaf19c613dc676448f847a09046f943d58d8a323c66881191ba50b8e65782e319b508e6290819e844f08e427e8d9c80030004a6d829f119a00041ea94db04ba089c466800107aa098470c8e211c3e195ca6d85f5105600bc0098949129a253c1308e191c42187412f8ca304663774103811111760b0430d822b05361f7c9048e0310c62dcc1c186ad1e062c8a1eac00129b60a7c70f800129b62334710848f1bba0a747488d09052a33bc43580a925524a9c1ea8e190baa22eca1a87fe891f0a7c01780131c3e37747108ac5053a515c6848849052a38646778259110e328c730848f16be126c709418584ca0aa41dc405b80b60614a4a43d5a5524a9c70c85d304b218321cec6231baa372c12d8c8e86ef17fc6bd8c8f04a637520dec39d0f3a323a01ac005001e0332000c0011c3e00d46ee94db037a0f520ffc26b236906f66d88e1f037a08cc6d88ddd1c3207fc6848293024e3654651827724ca0d0c31241ff805e004c7e88111022a328c4a98e12837b387c6ee81bd1a124324435826b03fd00d670f8ddd07aa0ddc70c8ddd005e004c6d88001046600d435794db10d6049c0848fd11a111abe01a837700022264139403586ee386470f8ddd0bea00bc0098db1000208cc651827704ea013c199804129b621ac44386bf0212116c7e88d09054a38844a6882516e2195c37f8035209d0dde70f8ddd07aa00046ee8db11c3e06f468488cd29b61abc43541bd805e004c11982931b2a09b41358ca31bf20a240888dc505821f7c3c093331c420c7c1bb410d821a06f244dc6570dfd21f6683828919f521c60548133237d21b63f0933290d702a48af479d8f3a374a317c62f1a7521863e28990800336c44308e1910d637741208e1f119a536c14a8e9119de382c24788871c26116c000486b9946233470f8e9124ca382a430ce1f1bba212614a829319de4aa46ca483f826635620a7c14f1f5d08e627e82391af520ee50583be906b1594875482f958a004c502482596da004c522481b83f610d2254c5eb07963c8c2544817902e381c20e8c9a902f105420b8c9e8fd30bfc0cd47b78a32517a3d4c2a30e3908e611c8c8e837b06f4668479b84be09743cd479d822633f23ccce9914f21eb2362c7990d891e36307878c8f374adc1dc4799823a045c672439d873a327408a8c668c5f18bc67a479786ca1ae416e40578136015a029c053140d018e02080490929017e083805f00c51e4e525872f8d8e0efa2a9c1eb0aa500ae0158bc88d8b318408d8c9c821b1b14630810d18cd1b16088811719511afe3a1830b2095017e02f81068d2f04746aa467d989630dc27b8bd28c5f044463746238c46327c12a8df28c47096412b8c948c070a4c70a443980b600dc09a84388bff17fc63d82591b1917fe126824b193d13f67bd824b046a321227acd2705263562264c1911ab112a61e48e8c884b106c45c43d78816105ca4c8e08873b04740888d02844f0a6c1dc41ff82520f02063c1371ab1015e011810b0bfd015630e8ca308b61224705941f0bf23994982403583fe187432b92790fa2218442486bf0cf900be02a845b1bba015c1eb802f1c2600d4063803b0c2a0e7470c821d0466097c1348db10002382c2448cef180e046c1528d0920761f4c3ee82c105463792000c6210bf21054322886b10da1f4c40a822700020f4a1cec0c72536015a063c035005e384c1eb80551b2a031c70c92591dfe0a7c15284891b62342470584150801031e1eb80350cc201546288c550c12189c92c8eff19020a9423c848b1d8608241af871913f21d142658e42806b00bc70983d700ae377402a8e21095200d401d8615043a08cc12f8db1018e37147e3865d09e9031e30a803b043a097c6d88269253638648c4820522b2166c0638cef02360e74684849b107d0e7602c80af00424d440db82cd0e320a841b540c79bf236c46288c5508f23b0c1af84c8806b38846ee845b18a231546ca92591dfe122470580350c0e031c70c824d04cf10541ce83d2818f122c23c8ec306be099c09382b6805f0f5c02b8ddd00aa116c23d84831c1633bc017842500761854603929b043a386412f8db109fa38841528d0901360434063903a89fb015c21283d70c2a00ec10e825f1b6208cc02a848319de11ec705802f1bba116c27e8d09013604342ffd27f018f4eac06344fd80ae10941eb8615007608741348df904be36c402a84831bba301c15084c9863e380a212c3d700aa120c92c43d79bba387c1ea84c91c26387c2128e190bea3774466805707ae13f46d882410c42536c1528d090546045481d87d70fa6213c3ee8645058210546f28e0b04d23a4227ec29f29b50f5e21284c91c26377470f8e1900ae388432b94db07ae36c412084f59b36049c68443d79c42384c02a829d07ad132670f8ddd00ae0f54247c95329b510966ee88cd00ae09b41338db1140a08f444c8df887af34245f287e8852f0a5c67743778546380a02bcddd00aa116c651805706ee0f5c709811d00ea33bc60384251c32096420e848f1a120a7468e8db0891f008c04d93f12722031a212cca300aa377402b837707ae384c03a8cef0046301c08e845b084a36c4027823f091e38841528d090136031c3c9879c891f08fc027805500ea33bc011811d08b6) (ReplayFast.packedGroup 6 0x247e4d587b114110a2e145935107c524763ce8a7c923738c45214919a08a28a2452c8a5279524569308a7c92270e1c723432f8a76233435e832f09c5242ea5b89d2906305ec41842b985722812474c5332521233e105820906e224b2195c381065523362c08ee2865f05ac2a194791e7e0f347168b1c844b0cec112832e8fc3160438487e0919338ec79248bb8cf603142c785b110aa20a477c90f528f921be7d582f78d7a1b1c17b484d82a205ac82183be85ef0bdc1df47b18b1e1ec4905405580aa0efa075c6bd0d8e03ac1df43df8a820f7a40ac70d077d1fb607b8b950a56078a3f1c1a707023c6a3f0cbaf24151f7ea478d688fb3421490547a9857a26423cfc12514511e7600989f68f37004c51b476587ba1d923c7c1af142907fe0ff8b708d4f1a9c8f5477f90b22c8a211c3f30a7a108a36ec7270ee91a564dd8013131119764e38013131906168238185145d0d4e2a3859102d61dfc1a9464b834e29a2312c54721a5187666e831b19e117fe14e88648be731ac69f82531a4517364ef86cf135d172e77c80548a6b0e1c4fb44a594b63b52236d1c917710cb62aa90f51f9211b2155cef714350a9e35e86c72736290a13dc013149907fe0098a4a830b14f41c3917c823314d488840e5822a046c62d40758232329a02ac58722c5000602a8ddd008e328c01780130002386412c8ac4800301d402a8ec7000101d665180551bba011c01780131b6208fc56240559bba011c651800100aa01d40848117023a33bc7098d5f090607ec08284e480eb015403a829d030a03947098ddd1c32011c0178013194610745a4844116da00040ff8b5f096e2d542448c0683ff384c70c802f0026107468b8b4880eb00040c280e51c26377470c8047005e004c651841d169211043098055046601d20c2c055030a098414e8efe830b000430480e51c2601541198ddd194600bc00980759b62242c03a8e2081cb0154023802f0026244c4e740559bba011c651802f00260004684811100aa38640728e13083a2db44e78b49027e1104244892116aa0ff498d40e580aa38646ee8ca31a1204440268233008e00bc0098001030a388445d861d16da0b04309847b0fba1f643cf884d0b9a371432e809f04f61a5478c80e4830b061414f80010cc217ca0c2c0551c3237746518d09022208cc01780131fa236c202acd090466011c01780130002182402a8e21030a098477f866703fe384c24d8b5f17ca1a1a0ffc0011dfe199c304925909061a1a0c2cddd1a1238846518111005e004c6d887e124fd015602a8db104c20a7c77f40558c4e000433086091a1201543578185041217c46408ec5065a390c26587a90d55061631380010cc237746038eff1902081436e40559bba189c00086091946172c32540479bba07fc6518001030a386412c82a7008e0aac4648e2103e6269c08b811d19de384c02a9324808f0a9c6ee8ca3030a386412c81ff0002342408880471c4222ec4d38613094a173402a847b027d17363f18000894b37740008dc51dfe0a1c9208cee808f0a7c77f80010c2a490402342a783fe129414e82a70772097477f44a59bba328c0c28e1904b207fc01780131a1204442528e210c3a22ec16087df0fba21bc42685ff1c26107424d85cd250117fe000861308f61f8c6ee8eff04ba301c99283c0894b061425281fe8be737740008c07119e3bfa252c29f0f363bfa0c2c1ff000218b43048ea903fe18b40c285f3094a4f1c2ff81fe894b388470980010c1218b4684849b094a2b44219864e8bff099415383b88be7000430484a5008e120c92087ec894b098413283b905363bfa0c2c001030a3b1a0ffc1ff1b62328c01780130002377411f878f094a3884999890b0fae384c42786251c3217fc2f98613283e4a02312c0010c1217fe0008abd008f00047e3925922b2011c31244a59b6207fc3c78ca31bba000425282a51dfe17fc60344a58002182425280751c251e3e6518ddd047e00bc00980011a121e7470c86090f1e3884999890b0faa384c3ca88e90c9e2fb469a848308fe3f1c31292588f3b37746518111047e00bc0098fd08f1f4a7c00045cb881608fc000842f11d2382c3c7879100521f4c40a927d0b960f4c22d8ec483ff23341198ca31b6200bc0098ddd03fe384c485879d1c41242e08e886c80eb377400082a5218a3bfc03a8c068f3b0ab491441ff8002377446682331b62328c017801303fe09d42ff8cef022e1e744368e208f3b0a947e341ff9bba013c00084a51c424ccc3ea87951bba1e7411980011216120c92c81ff180d242e274840b085e382c01480768f3b04ac09883c104d64962252c661094a189c3ce86aa919b00bc0098db1046634246ee8ca302223f4470c886d1c42000464c88cc91d3102c2178da50052382a467c48315a92336330879d0c4e192c35584cb0d0d232615383bc902f002401f907e8f03205c3c048b9802628ba44ec88513c11b7630a913b0dba17c244cc4b9098a2d7235fc6bf11d11ea635481cf04121ea2431ca7d1646466457c44b5a46a2e045c584b5172d212659a8a42905729740dd47ff9b76344427b8dc28f3b0e441dc8349253d1b7636e832c8f03383464e841b1c091b161438ce48d7f004c4a2417f82fe5092357c3c90796448a17fc2ff1f7118963339215043a001ca1a935107720c2c7ac429197e2)) (q (ReplayFast.packedGroup 6 0xb4593817b16d64a4c3638afd19b23fe456487050fe904860ad85af00c21ddc0bd85ad002609242a1832f036a51ac86e80d9039e44bc2538b6110e612fc429885510be20b441487a706a211b45a587cf16ae030483493a102420fc41e6806b1d5a110c62b850488db13b4225925308da2d5a1a8c87310be1e9c03090dd00262d8425f81cf28d603642a1817b0b0633643fa81691a162d5c1a88ac6894f51ac86e81cf225e03640da8543021201842d6801324163f4c429882d07be2bcc2538aef0f9e063c57844a789da112c9298af108db11242cb91ef0e4215e21efd46b21ba073c89783950a8601840bd8cd90fea05a41ef85af002601bc2708e1287bf02341ef9379033e3adc7dc43518182142c090901704b23b72197c15b00c200b40098b25270e3f4c1978ade8493056c030801304922dc423690dd039e51ac06c839500c2004c29d920b1fa6215c42f88470f4e0d445ad80e115ea12fc060850b111204843198ac088db01840098b7100c24374a3580d90212004c037858311d216cc429882d094e1c0c23644a780262d6c070906b168d11b62c185510b650926030802d00262c9427193871f55056e01680610026056c1248b2712aa0bd44e9424982b6150c030817b002611b486e94b7039e272c4e88fd30a7626bc66c87f50492272425b88ba88db00b40308013125e2c9434a912b0aca425409e8ade85eb06d40bd81e71e2244cc63e94210de200840488cd90695056e030802d00260bd40ad43518e06172a17ac06100260704a5b89d11162277a0e0c061002600b4591418f8b06398a0adc90b164d03a60a993e6813b211c7fa89a4813302640cc406f9eae2d12016c1a900c2160c009853b00de2be401689cf295a21cc0ad8b5510aa215c59a8ee1108e150c0e081511a963cfa016c0610026253c4a5806f15f205ec2d681e71e224edc80c919b07522dcc5b88b3509da150c63e80e923260d2c1b98151031a1bc407794210aea027401690ab1d96063a04ec4050a5e1d7c258402d80262d24162894d129214ec0d4858321022d7c2d8917b1dba214c42a86cd0d8618ec3f787f91dc21f9c71c8f0f06a2071417a8173013a00b42d0442d82a23ff487c418f82f6079c0c781cf01263c4437880ef02750a2e3be800080df01842c1801300de273c43988551dc23b52037c28b00c205ec2d7801303ce3c448108f21031e05440b5816702c20c340e78b35208607fc4a58021284201bc85d877a851710b40a8828b0b0614ec00980611e7251c2145d0bb0516024403085af0ef60002145c0130b5e160c030842d02a205ac59a828b03ce194423690bb0ef644ac03786bd222d11b62d7877d1acd10b6030842d00263ce493789ce885b018400981e725a610ae1458fbc88533a5c3f6428ba6ce2d2210fc4bf16bd01c6038842883c7082c800418f81ee3d02030c18f00c24a0c0f183a9077e24d40f4817b299a1594103d3030f49078e0c7928315d207a4030839317d5063e0f4817b00c20e4c0f1882b068a129ca668575036215948448f1c80231e2c0cc809900224b4494785d705ba3e32080c38f08d901861c781e926960e3c415834500c207a48e4817b03c616b490b857100b64a0c16a8787021216bc0808105254a49c407d808d09ce351c69983231ac10406415834500c207a48e4817b1d9a078c02c821f0b5a485c2b8805b286501861c7928303d247240bd8ecd03c61e1c08485af020a04040e792a500420184938818f00820114638885b09cd063e93881090b5e063c273885b007e0a2a0c7cd3d0d2e3272030c1e902f6485c0f18105254a073c8e48ecd020200843c3882b00c215c42d685af040e04240c78041008a34bc391885b022e046c2738c9c840f15dc2b8856518ea21943b98651100618a42158549085a462c81e92b2831f19442a48a2080c3485c2b8856503d205ec0f191c9068a04242d685af040e018407d810528924dbc9818549031e0efc95e84e71a1a358c69e8c9d02ae0964557482b871e20aa10fc03b043d20ae0f483b68f0f4a0c3c3941323211e1ea0981e91056038c0f4838f23921e1a415c84b28260d1494181e902f60e3c8d48101239220ac04cc19d0a920264004803b25a1212e0f48345282606640b0882b82ce1e1e8d488c501f51e0e10585db040a17b437183128dfb14643778ec08d230ed413c465b9dfe39a492c43f989da2da20bbc691209205dc1fc88428b9721cc2a8c5cb10a9113629d88730d7a43f20adc1571dcd04f629d813c80df15947b1406d90e6215c42388551dc2214c416853b0b0601bc088806d24a612842ab85510cb6113434981bf1f4a05cc19087870f064f1437e87ab0bee056c360884a8d5f37dc6fc463184560a7c8cb445398ee18c202dc34900b510e6053882a874f114c1d3426384c610e20c0c6af030108960bb82248f53004c3d446238256188a212c259084917d62fa9280928f41d401a462583d618923edcf7915a51c4624487da8b4316843884939802e2a8a499c4f31f01091e1238ffe8e47317466244cf99ae35c224bc24713e5023e9968719226e023c3f840fb820a073c07d40f38e46449a01ec44f099e03cc24b81b3036200f4010488982f61a740b0816701f62222498c0e30f4924a6299901088bb05ec22e905a890f23ac009894688ef121c23b483183d220c2490c4bf169d) (ReplayFast.packedGroup 6 0x3f5431c8ff102062962038c06f02ae51442c1802d077e14cc03085b3068a2a74482890712021c641c48e9b1d42215c411884705be2a142638071020601b40d1809d1519055e0ab8583077e14cc2d9885300de05cc6268f9f168105ce10f8157805a29bc03783bf0a6600b42c18c4d1f062a72038ca59150a194c03890e282473e7c58b406f877e00b403782df02ae45943fe888081bb02342d4406f80de2c541df85330b0601842d988551dc202ec091806f81ba069c03782cd071a4cb438f830d19b20d1403083bf0a66160c2d988531d1605d4843912501b2092405f81ad02a205cc1618467011a39b429691030d522e620b9c3bf0a6603740ba908701b201bc166838d00c204242d781730d523bbc88184e91fdd05ce03080dd077e14cc2c185b310a63a2c0d38175224a0c345cc40dd861a0772036c5330b0616cc429882d00da036406e81730aae49ec34782b5056e09f48fc417389d614cc2c185b310a63e940b984bf10ae208c42388551dc2167c05e81bf02a20d4421384550c7e13dc37d83211e2610dc385817686a313ac29988531f4a05cc78488570b3e01ac5ac90d90d961b0449e817708ce1c04251406d897e160c2a58d3900da1caa186c061077e14cc2c1830d0b662154197cee101750c3603782cd0e3e0e3466c8345077e14cc01685830b66215c42389070d8e3fe437b8a590c721c143f8808108cd0b361a2806f0b5e0e2438a406f859a2cfc10f806e859b0efc299858300c216cc42a8ee1017601ba10fc7e3077d01be03781dd805a2a6a037c02d102a29ba030c3bf00de07741669165077e018403781dd043e5144166917713710bd62cd9402859b00b45008994843f077403783bf214a3bc41df806f03ba429410f853309d6167c4db83fb2416530c1e6885310ae054442381751ff2210437b86fb134218e420683331361087e016899517be26720eec1dd077e45941df81dd00de01842998583043e51448a98b16843f0efc0ee8e3110aa3b8482083bf1c62215c423806f043e0ccc8b98b14843f05440f98199012607cc373815120a24dc432894171ac907761df83a900de048e0168a6280df077403083bf0a6613ac2c1859f02460d1466c821f1c62214c42a8e6700de0e244f3871f28a205d4843884101b20fc412482cd0e0a24f423342cd9c62215c42389e51ebe269a124c5d90951087e0ee802d1335048e0ee83bf0a6600b42c1874d0246266a081c213011635bc3bc409d820602720eecb9f00c100e601d8039063101fe1c4831520da0c6416782cd0426119c8ee807f04521fc415b82af0c4e44a2091d15313cd01be10582051e0d01861df806f03ba01bc0e089c1077e069c1a2806080df0efc8a0806f02460efc299802d14c61b446268a9a8247048c0378c4d00de0efc016821f0e1a267210fc391185907765008ae880df01bc5a083bf228a01bc0e0c02d14dd056e01683a914c501be1df9141005a01bc54e4123a2820efa090c3d109f501be49483be80c33c6c1b9924c805b0484016806f00c2004c0918af90a7621cc42a88571dc2211c2168b8e824700f4398803d038216bc030877d216a1bbc8098121005a01bca268cc1073206d400982a51dfa0b647138017001247bc8f480cf024613145aa41239b8e37841438cf2824300b4030803d0b5e07047bc85d0805b00f439880130b5e018401e802d119e0704a268cc1166a160c29985b30242217c3d388551cce214c416894f00de03641cc8b5f097e056c0918b4882b7494c250844b08921a3c5aa926b0a3e3d0a090d2cb0efa0a94809406f807a0704030944d10c100f601e80610ec500f601e806f0a9207040da85ad0242077438c8cbf0892056c2cc858321e613140608855105211a41e68a810a01056e037803d03ba16649fc81c10b3a1c640bd8061002644c40b187cf16a9048601e806f03821d340308013049204842cc93f90b3a056c0b19021139d056e12490c2807b070486e803d02b604243a680610b5e004c272877b01a602fc8068b5482b7070486e845b01c200f471888531e122154733815b0382166ca63871910be1e9c084806f036a018410f946b072a03643e08123817e048c0098a651fd2222457c421f80c2004c10f415b83821d3403080130242254483d932c807b07043a680610026092401e406f838243740ad80610212004c03785830b6a21547708853105a0704a3580d916be2d247cc925283bb1d340308013129604820adc1c121ba07040bd81cf02b61c640ee81c102b61c640e781b50e9a01842d68583002600f465f82f50892271c4e5921110a620b47d8946a82b707043a680610026056c124d4b711790776005801d226105de349817681ef0f3482b409d880a24f201ec03d013a52dc030801313be26bc2e68ef0813b00b4030801316420ea456f403d807a437401e812100c216bc009809d061a273a04ec1cf0e321c9c66c81b500c205ec009946b072a52dc3fa836d139a1974718829d10ae3f8404e403d824200b4030817b0b0616bc009892f0d2a2c840f3830d1636092407b81dd0aca15c42bb803d163a15fc35e9118861b4084790912b061a4462124cb1f125e2c6c908880910ae52d455a412180c2004c0908b750492283457e4249849201840098121005a2c9c0ad81090b5e1ddc1ef424980c2004c0908b752416215c423853b12aa))) (q (q (ReplayFast.packedGroup 6 0x56c57b4249a462073e57c817380262842067d0511eca0b2c833828e813309dc884827080e3116c061867b0d12034c674401fa462291400d89f7003e0e047bc94c9077d007e0ba8a110fee466c5268c4d1495006e941801b143628448cd801502e6292a00dc00d03d200140808831077e0d1473a8e5f03c5005647381a529950016002817b25060d14071816705f20262006c8ef019e00342cc854b0f860f1c00a853b1ef2524c35e801f25c2006c42b90fb1255007e00a802d120d006e3208015801a0fdc2a5400d8a96005400685e70bb21a2c923801b12e623aca20895c8037033c1e394d11a9d00565da80ce801b003400f85ef0036005403888f3005a24248bb8175130e09248e5407191de033c0e783c7001a179c00d85d900e2491c06685970d0a3dca038c0cf0bce176403885970a9d01c6016800d0bce17643458d4f044201c4a2088fe819f121c067897b0a4a1cbca6985258a66257c29280cf0bce17643428bdc8a67116c2f585d9019e1b8c2f3868317ee3872292c54b0afe23ba067c57d0026155c06785330a4a15f42ab857f800625c22bec557019e14cc47b88d322ee23aa2abc8c3090f004c47740cf819e23bc0168970819f033c0e7800d0bce007c00d85d9002a16543b881f11906171c95884cd0d0e1f7a067c8ef0afa121c00989430026073c2088557078e003400d854703d64f5453f80cf127e32ec49d457d8a66003400f801b002a00b447b87850afa00b446f81cf2036437446d453391de3134299424981b209222abc8b5002622fa2a8c2a5051d153e34290d08a9723bc299c013129d14be06981f51a75142ea478d591a6e1b9469d44fb88a2199424644e38a760dd47bf82c5100a20343fc8f3509c616ca27ac06f1ef2000a271c54f0a9a0d52270c2891b7e370c37a8db889870e2423344bd96a6004c51a44b7805a2372258c94b0953004c47644a7922e004c46a44a3897a2d22250d2a1255629dc1ad8ec288db14eca7344559d1e02a476181bb27a64aac65f444b876a13d461944379612372a216cd4f1d9235da213c59717d10a5e70f82971b2910160928a0e87f71ce418943df8b2e524a07cc0f922410f6e41c8a4c87a301bc50843c9879220844f043cb949a45dc52243c9911e2e041e2c4c317150ea66968d3a86c316bc3b7812486a3343c6c484f71b250cee1748f3305dd0c361c389ec810b021499c42cf8102259a0a5c31902960c4a166c38f00a5027604e8a44846b2134092405395b201bc029421f9fae2eaa0eec39103a71dcc1e041c186763e9a0d6c5170a5606820d1c5ff027505de43a812482e750a4526415b989a04920abc0030249054e3b7839103ee0ef2091d39b077d040e4018360817b17cc05e8c6904b234a206fc10301be36840e940db81b6280a081c0df18fe08d464440df992636846bf40dba532282205ec5f3049a092c639409d947a27dc108899080e3000c03785af013a1c7c2d58543173e14343528b9f0e3e0e341a2816b1cea33642a18071017a204486c852d02fa440c35481cf23d21fc486684670aca422c8d340bd8e3e022c040809708ce17641e485eb0796073c5da8f23243901c6352838d068a05ac73a854300e21b643708f23229e14b40cf928f18020ac413f94ce813b16bc037800302d60d142a181a707122e7c3b9923f00e21af4822853b2416215c4238ff9123d01c618c80710629023e996871f011e3a6c233408f839e03e4124407186065212037c06f005a2a6c8cf8b3f00df01bc0478071005a466c531406f811e01c403780030a7640d445286bd02a20d14a3c83191d323e3c0d4802d013a52b44cd409d805a2a22047c02d14de01c678b80711e2e027490588531d16023c0d394ad1381023e1a2800303e61e2c0b8808e813b01bc5954071941a2ba2037c06f167e01bc8cf81dc80df01c4001854300de07040d387b0811b069c1a285af0ee621cc4298e8b23ee0ee2038c071167e023403889c10a764b8442b8847013a20cc574409d83e614ec9708857108e214c74580030a860bdc0b59465011f447c1b98bea811b0704038c53b227e00b454d80030a8601be29d92731cde2292036c2951ba5018629c88cc800701bc6268003077e14cc2c185b310a621547338fe90246000c0ad83be800701bc0ab945100c204241df853309d600b42c1859f0b66214c42a88571d163b84423806d034e02f48a98175130625f44c09087224a036406f80db0d32210c0388add1fe23fd430f8b85078a132c0018b9102a6459a038c71907123a6c75081ad013a068a036c583005a0efc29980610212055c03794510b66215477088531e121c6403888810d7a2a741a2808d034a15643a7837306da09f405f806d14b205dc85680cd00820c62036c061005a160c1df853302ae01bca2885b310aa399c54e88531e121c647708071011a15643a781a506e60db405f836b059e09fc42b8cd9068a241c480890309f60f0c42382df0206023c0d18a85013a01b4546408d8b0602fc0df40718b5e160c01683bf0a660184084815700de16cc42b88470e3205440b983891d36241c5448345018201c42a482c308ce02340d68a591ff23fc435e86390632435c86341ad868a040a0bbc33b0576333a0b9c15700de1c641c48e9b077e05442c1802d0a6601842d98857108e241c1a280bf00e20b0c23383db011a) (ReplayFast.packedGroup 6 0x7cc02d8651012601f40ee92e709b2051203ec14b02820d14119805b1ede353c054936505064a0c0f98d7d077a200c03e8c4d02b60cfc081846f102e401a03ec1f30282052c02d834504663dbc3288083012601f42a48803071a0ef404382ff0491021e006805b046607cc0a0814b068a3dbc3288083012601f4471860b0e3e0e346a785491006002c538925b010e3a8c33b87e906d5021e6a78817038501f63b983bd0536037a02dc14b02820d1411981f300b6502491789eb118e086490a821b21e2002402085d703b20e2416c813b0e460ef47dc82a51c9e440c3b9808300fa375414a8e1480fb08cca0b83cf010d016e006814b02820d140058233029e02a403e92ab017a024c7d784f300b6065ca0b820f249235c20cbcd8d0c06375205ec1f30179053e0a58141068a07cc92a81a30466024c9d99416810f08cc975407d801a052c0a08345001607cc76180a9046e01f40438faf1d4613cc0a7836505a6065c5fa8938832f024c3888197031a0d14119820d180215742e985010dd22f541df42378466219414e814309062fb4811414b82820d1411983f714ee463c6bb81dd02960ddc106c00d068a002c119807d00b630042798d2517d9052e1198141068a0fdc8c78d770296077675592e70ca20ffc24484831759052e1198141068a0fdc267924924ad050611981f307820edc0a5820d05f208742ea86150c1e077411b81411afa08f46ea8d9d048a108211ec48f047a36cc12b8da6847b0a246cc414182820a3a11bc243026a3acc11b8257047a332c14a8db2846f37541228d9c83bb052c11981f3041a0be410e85d30c1e30041ce414b83e60edc0a58d771a9e02a4a1a85d50bba02a41048233053608dc3278c031f6619e40cc84551d95052e0a586891eca07cc0ee83b6829707cc1db83c10e720e240a5833b02b5052e0f983b707120f0439e87390e6a08cc17c833102960c4c0f1922d01f228ac2ef8eb51006035c11b918f18020f1a186c30d1425053e006818d029d05060a0943488ab14ac28d905287a30b7c09243cf85be0d821b8d08116d90cd629a8a4c83f3165c8f8850683b32a9c14e813a839f4bcc59541afa91202fc3d9401d803a227425c84bf171500765cb8885098a2e1a005c1cf003a002c25b801d039e23ec0d78951001614ec48b88dd140221cc4a0885510ae3b844238d4b27ca140a0d7c1cf003a245c506800a803b007400988f1035e076400981f8835f00740ec800b265a0dcc0098209041623c419a88f506e21c7c46881af0f710cd6996837304120814988858119fe19d46bb401d866a0074009800b11ea45dc468433580260824105833511b206d46fd401d803a0cd600581cf09c6129a00ec00b0026082410588d906e24efc468400b879e073c25383d10026007410482050416002c3b588f126ee21dc02588d1259607e622c88d880170f44009801d0356073c25381f903d623440d7800b11660af419a41af8412082c0d281af06de236219ac3d106f605d40e784a7066a3b5a1e8c01d039e251448b845507a223ec24391991259121e1cb932c88ab073c48b820504161dac4a893770d9221dc6ae400b8a8e3d940fa8f7d00164f4487443d1839e245c0f581f9838e002a00ec1cf09520f42005c205003a002c105816f03f234521e8c12511b90f3e0e786be87630824102918e83f317b42ed86e883b3129c0e7c209040a463c6bb85db0bd207643458489038617b48f881ce83b307640e18209040a35dc77f820504160ec40fc41d983b208241058367126907e639c82e883b308241028d7726ae0824102918f1aee12240e1820b03b21ce40e7d07707be32d20e1c1cf14c602dc5878a110026070c1fa8af8839f073c50881a7038605cc58b80b7161e48c40fb942317fa4a34a578b150d1215ec2598b0b160619ec38184eb018a1c6c45589b529362c1a0b9c0b7161e07e44da817315f21dbc508923103ee52bc58a86890f7e2c0a0fcc1cf016e2c3c3b782cb03f231e458591a316022c0c1e7839110ea4b7c58a86890dce4dc41a4867b1c4a505c32890ef0f5a14220e1c01315f202dc1b08b0e816f073c22a81c3016e0f420e1c1c314c645dc6268b1688ab298c0e1c02d142102de006817315f211544da892302b607cc58a85811422000c0d38543208a2c5c2d5920b10aa1a947708e3b2082070c5818151017202dc1ec90a902d2165c37e893322e1115622a8b1502e62be4a289283162e45dc5314455839e4a0c531920b10aa3b8405d8a1087ef485410c8041051d0f1e241814282b711540ad834920a20244926829b0131056e1fb84550cce08240f9815b078e48542cc854317d21a1c1ec8651282e495453a8489233a0ef222ac3f702b6101c1e3921509da16642a18eff14ee463c39a873923ca504424483de880f00340f9834920a202445bf83c126ba3ccc32c908301321cf439a873914ee463c11586bb007e396c17a8e4c87ef056c1e383f70a862aac6bb43f7989a504c0ad83c70b32150c5558d4f067e2ec432d433f801a4aac2a1859909da082405491e508de035436a87330db60f6433b83f7067e115413f85f1090e3ebc8ee84070041121e2a184ed02c606dc23b850088ab02a42a1828308aa1774358893287ef003410484651cc21a8414143c780062842124c19b033205e41d88f2e82b7092450782490026)) (q (ReplayFast.packedGroup 6 0x8947fa8ff91fe22d24365863d208e4124074812116a908360f58771000a25e4080405583d6151c3938775068a20c43c1838f048900560f28a2913ee4a0c00d8a1b148a1dc47a58a4b149a1c0c7b88015114e070c77c883100a907961cf8013041a29344fb81e503fe42ec430833d0efa004c8168a1b03d605ec476839f0736127449887a5066620bc0b382bf06ea0a9c42d92eb1cf10cf60098173073e07940ff877d205a116450d41e580261dac522833d016e0ef40098f79148629140f28e30867b004c3b5833d077b42ec4c8433d867a004c52287130b560e7c0848edf14860ef40da8cc1197e036422487a921da4bf42368a37100a1af41fc882d09fe28f4a3a8a2e877b004c2718a1a841b0ef43a68013073e27dc3bd801306f2264447685471eca104451b8a3d10b244ac50d81a503621c3c7b8820d114e2394521816b11ce070a07dc17b068e342c0ce82cf02c203eca2a802086f3004c1bc8f4f14350de61bc929d078f22bc40793e0877b1d34009839f13ee07ac3bd438d980a30441428bf0843316543a44181a5ba1ffc1448bc11c11036e62a8eb0816b0e3405a8619245e1b7c74192a701b61ce4759818104320a546ac8de707660c6c6ff42199d660ea418d8dc8830302d430c92a7245e1b7c7418cdb071a02d406d87390c324a9c7598cb707660c6c67040db81b602d430c821d000e4a9c0c093511f8d060606d80b50c32087400392a7251e0a3c9e987470b2a011a06dc38d229102d61c68e91043202d430a9241043a3e1400380451552036c1dc83bf074a0d6c9a840db803e02d430a821d1d220114554877101b62784001899081b702d47488615043a01149208aa9077e0e94003838d04323e149a8835b06c6485c05a8615043a3a44022924115520efc3b8876d01b60f1c15d8cad017e0f2a06dc0b50c2a0874748804524822aa41df87710eda060406d800314ad060615d8cad017e27da05ac0b5254e17542e985d703023704954838d067f0cfc7ba84e1073b37d4121c6f51c2906063a182050e32393c1668887086a0ecc8f640b5a04a1d0c10c8e91016a0ecc0c087191f9e4ae41a441819d220604022839c83033a441ce801f051e08747478e91111a183c3a180b50ee2061c0c084e90316431a0c0c21d0baa174c3a1876d0ee20e3405a83b3051e3a3c74883bd0d56183c14f8243050602bc10281810956145ca3083c795ae000c06d43bd851e08742ea8283001e174c118932a816b0a3c3a18771071a3a441db83bd008a08742ea9435015e02d400f888d05464c4c559801d1aa90ef6554883a843348549158219118e0a3a10cc2190012001c10d85d70baa485481282d90e32510c8de438d9d22249c486838d242a48ac1ce438d924e3a444868aa9071a0efc17e83891f723d641da8a0a871b249c748890d15520e340038041073a4d441df83a598c64b7427e82871a2213dc6dd439d95520d221c6c9271d222434554821d116e175430a83b5086a37041a4c2ff077d0cfe7ba86a31b950cee8c68619251e066216ac14d06c64b4416a42ffa5ba13f414a8d1b1c1213dc70e42f994c20e1c58942f59c1e362c1498dd2849f30340fe4077849e2fbc03b42e19ab2349c1498d3a85a719b403e400d801a130a07fc00d01fd0b3600682f482030034080407f801a01fa124c00d0c610916006845c847b00342324237801a0e92107c00d235d08360068a1c83e7003472a41dd801a3bca0ecc00d1eb5074e0068d24839f00347b541c5801a1c720d6c00d23b503f600680fc834700343f841a1801a41f20bcc00d0ced03b600680ec82e300342334165801a32c20adc00d2855053e006937e829700343ad4145801a19a20a0c00d2161040e0068ea281bf003489b40cf801a1c5a05ec00d1f5d02660068164812300347d14087801a3d22041c00d1ce101f600685f080430034010405b8c862e0a00fc01f00b60d240f983b706e641440a88091072202642a380831eca0b2c3c490db077e05c403e83db146228fc2888a3880fb003402d80990a8e436c0bc801f1eca1a2482882cb01060fa41a481f3059e02442d385af017a0edc1c88373078201f4912812501420be407c88970042050c60580ab014e16e46bb8579010e1c04159826101be073c067852e81bf02e40a881a90a5e07143d787f906ae0a24067ce1b1c2a341c65084251c11026602d834903e60edc1c881d3003f02f404c801f14350266006805b012207cc04c815b05f241440b09225112e0d240d680f9127a3de469280bd07821db491883b706e605440018ba916722e2c84c81a91da2483a05ec05b06922dfa04cc05b069202f4048905105be02640f983c1076e0e4414d87731eca1a2406740bd80b60d24048905105be02640f983b70536101c6bb87db231a17841df405b80b6281405e80df00b600b42c18c4d0a7629648a98adc817b016c05e834501be2b6c50681c281bf02f41a280df02060b2c37383bf1eca1a24041805b038619443678e1d0ab6385a081c05b15ad037e05e834500b648c40ad8a03189a0f4205ec05b017a48c456b81030006037a081c0bd03e61f6c7bc815b05c23d9c98685c8817b49341c480bd00b60b3205ec0bd01bf016c50240bd83e60edc1b983c100b60b2c3b783bf15b61b1c1dd8adc810f07cc1db82a30d1207cc21a407d8a2614840d0405b8466) (q (ReplayFast.packedGroup 6 0x5452585910eea29044fb939f06fe0f1a00ac01306724e9c00a40b1800a004c07480b101ba03ac52540dd820203a4009859309d6151c36e8a411ca248e44fb8a2f023228f2060c0050162003406080e903fe1c0c514859301ba29044898a7c81bb03a40ff87031452244c00840c1801a0404002805501d228a42c48127034e3e7c3d793d681630034002805501d203f40ff8123024a049c0588fd7164502c60808b5519b21c645148127034e14dc060858909d612c40848f9f06d23a140ba8387100e220c41388370d1e0fc434d855502a202c45aa8cd30c2e11a2058c5470a6e1624058867504321af437d86f709f20ccc9dd863901ed02c62aa80c108d602c419684b301ba2d7a093c0d914f9049602a800d000a03f40ff879f024703a4075c12701d503f60068101000a0154074812301fa004c4fb81eb06f103f63938005001a03a45148a7d024a1dd4258854703d6512c5be80fd06e6070441740718e4e01c2091c00d01d20154091812786fe3e7c40293e08247003448c80e880e304240384101951e290a07dc0f905650156006805510c10366008900e80ab036400281f5000a003403d80eb00f629f451481ef1646015480740eb802600564fb8015201d0366006800503fe1dd443080d901d309ec5b940d983ea01ec06c8bfd123a2df42a98373025e0ca441c40d9838e2122006c005001a03640e4801507e90366526923114961c0c00f89f701b23c140ba88a71152399c77c8a4b03ee0d1441188470b4603a41df84eb0b0e1b1c3948537108613e451b86f7081a411c51740e98a8e16441a9816b112a1a3482393d50a0201ac2598a2f147a0f3421140d9949626440e18071146e27dc0fb8184801b00141e881c301b203a407580bf068a48c40fb928319b22eac54d81a7100e0e1c7cf854d0e021ebc0df8151249e06640be8389001a00dc65c40eb803e03aa074c01f01d203ae91889e481d303ac0749231043d03a605f801f002203a2075d231167d03661e881c3000a007c39380d901d627045a080bf00e203a459580110b261d92075c1f70a8e1c9c00f80eb017e01c40748011034e02ec0ba90450f5e2e4474593d5224a2e6a075d283003e279c4cd87031e0a229c77c947d207e0bdc4ed40d981b20f440e18005003e03ac4f3899b070a0eec11a881f0d7a048a075c727003e02fc03880e900222a441a782f7172103a667794af01a503661e881c3073e001406c80bf068a01543128553024e33ba06cc1f1003e23144f3838320f2229c0808ef9264640fc07589da800b291406c8005152903660628ba701d2069c0ba80fb02da1ebc74581cb01b205cc4f08071224a2e2c7778b9682e7007c412416d904a03145d380bb003e2782074c825018a2e9c59c8709000a2a541c090cb06560ea43de82870b090316412816d175203140748a9507123fda074c0c5071e2092062c0e9104a05cc0f280c508a6034a062c0e9171629140628cb7104a07940e482fa83cb05b45d48a95070e29140748b8b018a3384074882502ef007c069416d989a2092074c82502ee20940b6834501d20ee4522820705f63de45ce8589003e07944f040e9904a081c17d816d1ef22e745228589003e27843b68ba901d2129459c40e9904a1db45d48a45040e0bec0d3816d1ef22e742c4801f13c202fc8028719104a1db45d4820707660bec0b68f79068a007c4b7815101d2028c0208523070e4912074c16d104a1db410383b305f6007c4f08a45017e3de40748ce0840f05b47bc8b9d148a1624412801f13c23e2c5f5876d00222ea40f2caa11daa0e2459c41cf8ae215ac2bb80a7244607367a6819882db2094522859b024a1db4a28816c82ef31345d44173904a05dc522416d8cb6011c01d904a82c705d40d381cd20820e1c3d78ee11756279c7458855119244940e587a317222e6c06c84cb17090486282834881f729145d49045174d03a60e48335070e000c5d440a3806a033408180a906d900460f280150146001454a8a7d003e266c008876d15361f643d88a0d1512156443780b68023079400a80a3000a29f454a8003153a004405b8f790ee5004600a81e50146001453e801f133602fc54a80030a86240c0088a9b0e062324544816900c205440b187eb098e12fc5428a8d01fe132a030c5971e7a1f3c35e806115090046001859910e6215442b8ee1108e2e3c81485a4800b00b44b78825002204940f4800502010046016882525062ce400f89e1017e07a44b7817b0b5a53341c988750aca15d42bb81b303622e9c2c7801102e6422419b82c529523f6c66d8b9d0a621432008c345109a073c00840a3802a079405180e901f61dbc8168b2281f71dfc2d7801f0ee24a0c59f89c1024a02fc1a2883109a20efc0a8853e81d316bc00a81e514fa007c3b881f70ede0f444cd8a9b153a070c1a2807115120bdc1dd8373076d028e00a81e500aa29f400f87710ede266c1b08a9b153a01c454482f709a901560f580550ede1dac4a581ff0146070c3d281eb02f6059c071885b0855028e4a581eb02f605b444f883d1fd22d9c2c8820680ab16bc092817b0b5e01545b98771068a2eac11a924e80ab015438785a303d606a42a383831ee2229c45487fb1cce211c3f9835906ae0d5416482c7041a252c3ba8f79166a13ac2c488450146197c07480fb105d03a62c48537129a) (ReplayFast.packedGroup 6 0x35dc4388274810b19b43308d76801b16bc006403381020082015c02b00663db41a38e9080d313b4602816b07de0a1a019c03321720c0c01585210d3a3a42019c02b009213b486b820509e6144c748803302d6037c6148c27179211f40548021010a098477d403380563a4427690d70a3a144c1f7847b050e30142778647012e1112015c033005601a40f7812781be2f22034c51f0a2604bc015830900d214742218033050e301418182cb042a097c15f80df05e213ba06fc5fd182101a60978033050e30140158303061e0c2402282cb040a15bc2b684f109e61474290855f0a264a6c3078125087e08747cb826101be1d240938e6b00d207dc0954069850e30142b7851f054e18942df8761028e0a040344147850e30142b8856f054246ac17d412b89ca03fc559412789ba007c15340338056011416582050a3a144c019816b1fd602a413d812b026a01a4221809f84c24aa2019c02b059614742898033088610f40c381351fd63482019c02b03de0b2c102851d0a264a6c6da8261087e3e5c0d082b280573044097826f060a049c1698c050056058c1028d9f0402490494d825f17a630dc61f8c27179e2ffc01983c3028e027c101903a805700ac09742d385a604ba178d0c50c6d0b4e169860c824f04bc137830b024d0b4e165888684df19f42768848825f0b4c448826f00763c2c8c48123038604bc1948307177e0bc45e6426f8a261474221860f087e2244169852104423dbc1378e6c865304bc5eb82f118b10c1e33a8295025e2f441788c2085f71be461842d38a3a144c169844305ef183c89c42d385961474289941b114210f2165c27b09ae13642b6851d0abe144c16584950c2a0b4c2218097251d0b4e30a8287180a13bc8ac8647016a0874a2b800726a21a943bd8c22859709ec24184d9059321ac0b542c7850e301215fcbc7178a0c745e1428797920a1c60842a78efa314213dc51d0a2610fc94d843c847313b475d41cd9b7e0a1c6ea417784f608e40bb81cd050b0ecc7e3427b8472199c0bb8f970d0e18243088267a0c6495437a9259076a0e8a11cc2391f2e05dc14c425b9b7a1b146e9425384420d0c10e4247829a052418a4239803e348211ac76d002908966268014839b1a2443a801480c3462403041ab84b623f20ccd18f1aee066439c868914ee0e343088245014e1224849866304723eb400a934722fe0e443b485190a0248841838366833335dc1c6801f14ee06648c78225039a081c30480d30766297434080cd014e08e471581ab0632061c34885d3220e00d49de41ab835620049ad41cda31e08e401f8234833308946bb918f003e0e3453b8199040e463c11281991aee08e400f838d14ee073439a8681214d073611c8247244638ac0e64247876e1d5c1c4935a848b08e4332850f0d0e1cd47584225868a089211cc73d09161a2211ad18f267e463c1df83ef25ba1ffc1428350844b0ed4285421f829a0b72106c0b522b101a6290851d09e601a2103c0d3019a122c0538e2b0e6a143a0f7c615008a08720f1c1e31dfd066601b803f033107aea4890fe83cb02a47a641e3a9b644ec7e34173853e35da046c5d50119023e1cb808e80b701040b9403d80b62b6a014c029007903c60788446838f243419d41c18596521a0dfc01f290d0496104812483470d1c3bc41a18082188a0c7c1e30015061610586b500f905fe74d81a282e70b7c40b416d89e624e20b5cc0502c730441448c42821f0a3c8af8d7680d301a401040e586064d7206ccbf118860a4c608407580ea3274072810f18c901d606c807482ab3284647829318f50156014805482a3013c31a93328283040c1b740e581ca264c64e413d983a307c2bc412f978e294461741278a2608e2072c99301c9049631382d2824709a44f541198d721c92089cb8913be131425c8b92821f04540878c5e81b3044c06c40759956047403a410182aa04041298d7881c3004c0708b64821711fc73f410184b2055207ec005098a273a07bc09122a103ae002931b16a903a633286130d15037671a927a81b3264c655810b19a903060d08f31004102ee18f8dac816f05fc05e40b18c2a3a92046c5dd08a20502030cf6d091901562fc8266807b17e420d824680371d3400ac03d002a00342d7801b079627da00dc015001a006c01ec03d00aa070c00a800d00063de4046403d80aa070c00a800d007a000c54e84f502d6018202ac015001a00f402a80b7153a406453780618006007c2a18011133602fc0308a9b0e3202c2030c70300c2063c54440b780aa00540068003016e03045d5801f0a86279c05d818f1dc22e4442a87cf22b62e12060c1a70b063e7c82287af27ae007c4f240b780aa00540068003089a140a02ac015001a05448ab8055002a003401e8003153a406400f8543002229bc4cd8719017e02c662a850d19dd015600a800d02a200f402a8a9d027a2a6a02ac015001a007c0b14015802a28a407480b1002a1e7c00a8a2901d20154058c03d0a76245202ac015000a030402a8a7d01b2520a02ac015018228a407481a71ef23d845b84015802603a400a837d00aa02dc00980e9002a01541be80b101ba286c94e88ad1e6a3de448d40dd8026005402a93bf13ee52dc43040b79e2a292a058c01500aa02dc46580e8802b0ce4074837d002a1d4c15e83aa802b004c07480050162))))) (q (q (q (ReplayFast.packedGroup 6 0x5960548254829b03a402a80a905c2007c8af411994ea40dc1db405581d210d40bb805f0912120c22d8fb51a4e35146a99241206e0edc6a6805518de097c69840559aaa34c411982611aae01541548d5a81d30bac5f08be301ca0a64074915902ee017c1d3873d016a0d7c9a540e981ca05dc02f83a717c6007c14c861526a2001c05780b32312087498e82a301d21dc439a81df0e7a040605980070af2046401584e7050103a60729159053103966ac8d3b052a32da03fc303143d017e074814d00ca017c020820b014e00842bb81770202039489d9241206e00d40b2807f037505960b2801481d3017c032817702020394245933f091218541df867d048a169c2d5877300be019400f886b0082441c0bb80e5091611e4920903704161cd428a8179033a067c1d980e880bf08d402f411988ea11ec3a58cbf00562382074c25f055d017e02f8065033605dc242887f0ad245643318bcb058e03a40a6835d05b9017e032811905fa066c0248177090a0c0c080820b10fe02c42b48d3522b2198c5e582c701d2053416e81b9020606d402f91030a323cfc16187ac80bf0b1c5e583b704161dcc379801f03e616f402f82b4833701940bb811902960c0c08083bf22b20e920b8c2dd002e4d420a5c597118104662b48065239a4622080d18d0d6a0c1439c914d1eda07e2032c11900ca02368c78d4f0cce3dda032c1190d6a0234080873902960edc2508a7503320e4c1c5904d00ca05b20a5c739060247ca080c2e1011b02340bb8d770152035402180d3026604a49928d2b076a0ecc08c86b50336182c0928101029609fc16e41019a821932046c1190d6a05c46bb92ab01b202341b2836308ee3f34080860b024a058c00a410185ea35dc05483b5032e066c7a681008337065c17a83b5026604060aa8691088210740808acc811b05c46bb80a901b24aac1da81190d6a082c7478dc11d7e4f4c16a85d50af202342cb86e282e3046439c8611091605c47618a77071a143c76181991f5a0ecc0ea82b482e305c414381b5033105c608c873907664c9c84941678e6a312208cc1d902ee046439e848b231e199c79d82670531046608c918f02ce0d949e980170f2d059e0ec8177039e04648c792a10522082c085874b01ae0a041ef835b05320ed40cd8cd90632061c0b3817102b644d4328826683370efc83186cf038504660ec81cf02ee11e408c8ec301520d9428a81e91d62149c0cd41e98a42066e00f8f4d215a066c1da819e823305dc2418489039e29dc0cc838d09f64a0ca668eb10e6a04620e7c01f0aca15d40a682870332463c0f481cf068a4222143c5770ad615c42b2836301ad0a06054909684d709ac70e41d988960762139c2f31b1d09ae6c982931bb507666bb8d4f0152076412ac01f2159084621b82551bc507661778319038506ae1ef8a5281eb00ec8c440e98e9603a205bc17b01ea079c78880b7027506a607581fa832b4efc4fb4193832606a432541938f1e27c2033c26100cd02760028861013a004c5af821114f9062e03d8652820306ac080418386221d440e1414f9c360a4c6c8411f80260ae207cc26b1edd03ae0e4801081bf02bc052828c811f02cc73e40658cc61c9202ecdcb05ca372201ec205041235da01cc303033e097c600400f872e3ba48a886a50d3e4cb40079161030a453c36b856925ae0d9c14f803906161c7c7dc84f112da16fc01e8a290672368a01ec36b06ce01740fa886b106a00f42c5861c80bb3acc0fa915e80733ba41cb932d001e453c36b92d70b7e4544352869f22c206147dc88790ad207d401c403d8e5a004c2c640399a9e10b408f80d2801f45448c28ee9072e4cb4352871f0b5601940ec85bb0b7a16fc04780eb28ae003c34480b119023eb43098be908b600e40518035006e00fc22085230812060ca238c1917b62fe460e8c97176500e6a2b8e9b231e0a4414f812b00ba05c40c88038801f454404780eb28ae3ba403285bf0b7a16ec1cb932d03b2461438f8e9b0d4a037c10b878d0c3605c40518dd5001e12440ad8e81007a127c6ef40dfa8ae10b406f8d4f23ca010c01f829f006e212407c8865105d03e675392dc81d7023c77480650b7a16ec1cb932d03b20854075842d1a9e479438240eb842a023c7748065072e4cb40ec915119023eb4075918f053e2582075d32d0e3e068c05140df86da15d4996828d01a60f94051408f83ea01968a88397265a4b5c11b814f01be01948c28397265a1c7c74d8549031606540c984df0632085c04780f9201204fa06fc1fb19ee51aa032c397265a454496b814f0e3e16ac03282170c2a023c72790250abe3ee495c805d05fa3f2a032c397230a454496b932d046e053c06f8ee90d4a16ac032827d04e6353c09b82f501d609ee00293bf002109ce39e8ec50c2609cc14893ad06c60c4c0c4831684e704dc7658dcd062e11041b184b518764eb2032c38d231e01947d440df842a0e5c99692d7046e45448c280df1d8a09cc96581fb068e219a139c29f1932064413940df9a9e35dc0698137053e037c32484b505e909be2518b5e81c733641a382cf01c605c2129c76b265d030e2c580c28407010485e42018e324f4a0fbc899097907be2bb80d68187262c0618a22834321ac40d4163841209fc07b414783f60f8a097c04104a504ae6e88c8f1baa325c6ce40df9a9e) (ReplayFast.packedGroup 6 0x2b12071c13301c503e604281731b5902166ac812d010a04dc6a7828f054637fc191831f1bce37d417e80f8810b04b40118085027e353c136878c810b383c0988d77054637fc0998ca1010a375c11f812d0c4e008c683805102120c7c6fa81410646379c0bc814d1c3905e63058184829b363c0138605049e09cc0c48d1a8283102c20b8e891c1104c6050812d0c4e088c01e82f71da6183c6fa8e1f02620534182877b0eea033c10c41318eba0c7c6ff412d8046341c6eb81091c2a40ec31082410fae213c098828f1aee356409981371942383c24b841d1a3604b432241319ab238540988ca11bae008c6838109027204cc7078ce91a9e409c009880b1c12186c0cd8df507420a8c6ff41319bae008c683903b0faa1e541208d590262323467441318046341c81d87d7109e09043108109026e383c24b841d1a3610043228d8f025b17dc8c68e1c804704c470f8d59025a32840948ce900460a3c7078dd7021205047048417032505066ac812d194204a46748023051e375c0848141081605e470d818d00fd05e66ac81290aa105060a08d5902520a3c0bc8d5902520a3c6a7879919d204b46508e0f1bae0424002807f004608fc4368151002650020a0cd5902520a3c057812d1942353c01e85bb0332050430d8e99092619c4152801501ee0a0a0a0cce91c1e3824248841708c2050451641999ab204b4650812919d2008c1478dd70212102c0c9c29d054a36b470d818d847e05420bcc2a51c35050600980a1168504c60988d5881db04e46ac407d818e353a035c83f1941009670a8dd70466409c6d6825d053e03b4012807c805301ac70a823304461884014885d04ee38243eb8e991eda213c205830b0c8a17dc70e40ed858249a46d240bb907e353a050ce1f03e601546fa83b31bfe02846a7831b063e379c6d687e500ce090c70e40a19c3e01541d980bb01da02840768e1f00aa0ecc05d947e81db387c02a83b31bfe07cc6fa831b1bce019443581291c3e01541d98dff03e637d418d8de700ca02ec3f28e1d056e019c1ce40bb9c3e01541d98dff03e637d405d8e1f00aa0ecc6ff81f31bea0a7c18d8d771bce019c3f2833e81c70a7c14740c380ce3852050cd7704aa0ad203fc29d1b5901f619f918d1a35003e03e800f00fe164c00987c5017e2c8c5b8834f0d920f740e1407f8026030c06986890e8101f62ca82530ed6151c9258d8107621c4c7968611001e004c10781c506e6273c0098193017e218c53e8f7903ba417c05087ba80d31c7c2ca876b1e5a094c30880ec801f016c15c822f002601a46a7800f23722bec373803982f23872007c05b00d2353c11782b9007209fc35283970762151c38f807f00fa02447a3800f01c6071a03fc013042a186c30c94571bb6334405f807e80d3004c11782b900b600e413f85470e3e16ac8ac8689039a067c79d82910b26109c8318afb00d20d8c08593c9028217043ac800e828308bc15c801300b600e48ac868905221c7c2d581cd04fe3cec0cf8547084e418c034836302162bec30991510a521bb40cc807f926e2742034cafb062e0c4c0c6834706ee4aea01cc5470e3e0a3c8c783970d4a15a4058836d06ce1da415881b705b20bf4296803880b716ac38f822f0572151c28680d30b262cd4034805b01520334856804300fe03648bf867c80ff16ac38f822f0572016c05480cd00860b0c8568f4d0a8e14340698593166a01a401a801300fe0504135890f0dce1c14007823128ae1bbc22d86e30c1604aa0a0cafb0e0a515c872407f858602a485685ab0e3e08bc15c85470a1a034c2c98b3500d2004c758917f06c621dc18b8af880b7151c28680d30b262cd40348fa1006a35dc1c6856924461224758917f020601fc382805b038501fea2b92dc80d33e8401a886b22be01040a08e2b00fe2074034867c85870ae406985930e3e16ac9e48d81058621ac8af816b1c550b0e15c80d30b264f246c082e0857305ec0fd822f222905ee117817b07324b2c816909d054a36a2117c22f0e3e16ac15c80d30b360afc0fd8be128a6488c7a690f122a24614347809c857f034c7d08a5d198232f467b823725910ae615c81c9002242ca15cc22f03f652fc3e2422f8e3e16543b58f2d04a618441cb932d01d906662489233272609ba01fd18d007e463c3339093231a00fc39c925881b707ec14c403fa31a184401f81990e6e1cfc06d8bed0d0e08bc3338a772821036e0cc8737231a036c14090ac854f29dc1c69222850302a40538a77071a3ac206dc1990e7e1cdc39c918d1dfe0824064828109e6052406d4281a85a02f40004199a31a0734344909314ee0e34245866324463d9477f8199050108be278838d0412199c03e4199833207b402a40fb8bc600fc856822f01f50a362cc8cbf0a2a02243398a76850f07ec7e142818efa3bfa13cc87d19f909560209106843f07ec17041f3876a01520f4c2dd0bca0a0a0efc5ab1d1e087c2bc41d9898a00120b7c3df02dd073e002802d1451018e7478f6d00c6125405492f081a311f402180d0839b18440cfc6670d0900360a9800c833b137426d83ea82ff09dc1158279042a020c0bf419b84d24a3a0bccddb052a33b2077c0a5220e03bc010414d9bea379c18e8dac8233073467340e9862e002a02ac0e900aa053402f8667023205e48ba81c31eee0c5a0bcc05501d2)) (q (ReplayFast.packedGroup 6 0x2f66ee8fbb19dd02de11280b6817700140378a1b206a292a05bc675000a01bc50d87e11495026e1d98054812b01546af400b9aee01e4005807b1dfd0216a28801480f707cc02f83fa80f335dc03c8085231e120c244807b0126110203dc00b1aee1a0477f87390e6a463c04d80b700f2120c042859b017602546aa84b103a6251c1b8801300f627da04dc33109e6026c12240958192122424183311aaa02f404a8429174502f627981b1048902561b880131aae025497540bb8192032c241833102520e347e282450136079c0dd80bb047a2f9474b932c817709ec1b840b79eca01e204ac4b3096228bc0d68780810b35dc77f87350e7201e40058331231e0e34042828101963ac404a809b03a602dc3289383035a08b4313862b018206ec07d831706ba03c205bc7390196025439a8489016d026e1988149013502de198815b02c2026e0b68316812b4db41a3818e80f3463c04a809b1aee1cd439c86810cfe002c2cd877b06620e341538eb100f202441438035040e3f0c0eb81d50ece068c82a409b802a48dc0058fa103b902560439237010e35dc24188d6810f1dac00a4085a31e120c6bb407f88061a9a005c01500161db477f400b8e26463c6bb8281071a01fc0428eff0e72070c06584890b563ac400580870376074c0b78d1505de0d74078834a810f05b40a48d14810b01fc6bb918f09062494143407f871a35dc2d58713231e3ac496581b108f2120c140859b211201fc1538f4d010a021c3b585c6810f070c00087391a2902160ea81d7037a273c34a8f1f038501fe1c68d770b561c4c8c78eb10362002c2418281019603bc0f3800b017a050a03ec7b5143501e610580e880d7033c043877680b3336401940258b2a094a011c023004a028443040259ab20094035405780820162012c05700e6375c707811b19d20454683811d1942356405280251c36008c00a80790d52497a03cc0251c360ab40ea889280e73564035c0a1004606a470f4059854a35da028c733005338ac7a64025805232846eb8051022e33a40888d07004a0104011910680a3028401188608053009401d929b1c2a00a4134825f1bea36b401286f51c3a3c2c18293b88053009494d803b043a186470e8d5903220e72012cd8f004a01440358073194201646a782331886311c21d8e15047609440148dac80e7092c6eb406b804a35dc6ac806b1b5a0a846ff807319420c7c0c88df480e701ac6d68d59004a037c6a78d771bae01446c780231886311c01393330fa2480485687c91c12346ca1886071c3a07f416f82e71bce00d403981d5264a29747e683651d2501ce6a7802324ee028410f84cd264901ae012829d1aed015e25992f880a3014465084c9004a37d46bb829d1b5a0c7c88740519bae00946bb807f004a353c6c7824b1c1e0474013802302a2105c70480498086441a012cd4f004a32840248dd71c1e341c24d81110d1e008c4ee8be501a501266838dd7004a32840888d8f0496009c0268d4f1aee02a4011846300e636b43c887c901a201247048df50c0e07f417690ad1a3501266eb8d07004a32846a780231aee034470484251c2a0994011945703e6387a014c2631be900966a78037085a008e0148d4f1aee009470d8dd70046341c02480bb1942014403e8e0f09360284035805716be134c5f283d7169101ae014804900fa383c1198d4f1aee009470d80231a0e36b415b8d9b0caa37041cb801480af0a6c132901e80a300a46c780490176328401382331a9e009470d8dd70046341c70a85fb114610740638e0e809300a46a78d8f004a386c6eb80231a0e012470a824d00fa383c24d8ad109a612bc2568be5159a145c2b08acf083a130465080050266170a024c0291a9e0094024883f1942031c70d80231a0e383c24d8ad109a62f941eb8acc809300a46a78d8f1bae092c03540299bae01246d68029047e0904650929b1c2900a60118d07004a386c93f87d30fba1f543d080511bae04241608079010a33a404d80e70936383c04a802901da3282014cdd70046341c0128e1b24fe1f4c3ee81090582004c02b845b005102560118d07004a386c028927f0faa1e840848ce90136039c24d8e0f0932004c3ca929b194204ec9f8805725ea4a52042c7d710a2008c68380251c36356409b8e0f002a126c3a685ce80f3375c0118d07004a386c93f87d30fba042408f82c080930254024801f105d01260428095051e0a6c6ff80231a0e375c0128e1b02123104622825d04c2097c6fa8e15194204fc21284b3064201e4704841f0826012430d819d1082502c0024095846602146eb803d012a3b3c70a825904ae32846fa801f032202dc0c54095804a375c01184d3012a03b46508259018502560128e1b0046341c707849b01422d7c0098a3c810b375c0338e15010a09640354085804a019c70a80231a0e375c70d8109010a025465084251c123a64748847d04ba383c6fa841d00f1025609a825f1c1e2b3474884151c11021601280671c2a386c6eb80231a0e134c0428e9115a2382424d84251c1e04d465040858816375c084809504ba32846fa8079867201e41604025810a36b407c80671c2a375c0428dad01f235640718ca104b202841548dff004a0e846fa825d105d009670a80851b5a03e46ac80e319420a7c14781371c1e10746eb82590142008c6838109004a) (q (ReplayFast.packedGroup 6 0x960758713005a0d340128f9503860b1416b4025804a00b4042884929760312042c063004b4ad401286110ed6083c03ec003096100b6016808507324cb4034807d000900b60168099800607fa03ec003005a07fc042944d00fa004c4c880850b5e020c263800307321c1c99692cb036a1cc407982a509ce0afc91980f70c2a005a042c08500fb02348168062805b000c016807d164502360018b2280fb0214016c07d005a40b40464095800628a2046c0830006330496583990e620a740bd8a27131e28ec15e853d06720eb46078dcf1b3a20141938fa480fb5134001807c810b004c50d402d805a286c00185af0e4e1742041c8b900062d2203dc003051501e61cd8a6a80df000c41740679ba6323c20b8dd080cb00dc01d8d4e80c7000c0e7405f9a9e37046bb405d9bba045c6774055800607dc2628920808b000c1b88013145e28f425d8004801b000c00680451f8d003601f8619001a4a3c0008003007e0034748861904360ec4023859b0e7212543bd82371d1d011e001877c807f023492c400d800600fc0068045851e1ce43be401f800607ec175400d800600fc006873b0ef90036001803f0efa000c01f800d003e084c18580890c320ec439c87330ef6049c11b8e8f0af2125424980b307da10bca52843104ee08a401081b103f6039201fc003001a084c04486191f8e24440cf859b0e6e000462880d7076209f402c401f80061b7c3be8fc722b22442006c0030c3246341d88f6d1e1600ec006801f0b2e19cc28c80010efa1ce43bd86d5229e018a00fcf0b007600048c68f6d001a1b9c2cd86190e72125403186e900061ad43bd839710f100360f1828f0e7215a40fc90e08013000c102820900f1000e00f8047001a07cc0228065000601ec01f81c28007011c006877100120114032809b237a0d9c059871923a61db40f98d4f248a10b406990ad02d2000a006c00d008a011c0f98065013600243b983670e3e0dac0598099008e015402280650012026c1b38d4f0cce073479d8266808f011492c805d01520034023405d808a3bfa023cf4d008d000e18887510005014e7488927121a0bfa022c00d008a014c04a8e91016a002402e805f00de0834041809b0ee63ee443c871f092a3a6c03382050d52058c989821701fd020e04a805d00be01bc022820d122101be004828506cd0176022924125524a9c30c805d10d60cfa02ec0450012014c04a83af05fa21ac1b34053801a48ac0374045808a0e240294045808a48a2029c00d001101160f98055008a010402980090ee207c42dd888b10d6457c21c800902a6169c15782b504c202c40b58e2b0cd64d2419f405380a60854022804100aa0814445886b0146020c11582ae80a701140208f6d227627fc435915f01a63dd40d5805c808b01540f98205010a1db40a980b7001201bc1b38fb910f21c7c109915906d63a6c02981b9020602040be8811008a02ec24a87ad085e05fa05dc06f02fa20440f98eb3016e13a41f38549218e09840d7831f0636331a022c2050926011486b815b079102160068084802f005c7074085810a1dca02fc06f001202ec05a8213042a0c0c38c83050182017c17e9148817701bc17e80b7060a011c94d86ae816f1dcc061875900be01bc1828303040a00248b086a90c36048405b814b0a82137c05d40c38ee6002402f828f06ca026c0378305060608143b4851904fe03dc30d812080cf1394033406f81860efc04280c9018e01bc48840c99eda48f40f583a522b20bfa063cf6d26ba456443f86eb0749030e0618911018e07ac06180c71eda1f942a18120818f030c037c1f31d66026c0378054818702147b6817726ba15a40fc4085810a0022001c30d00060be205dc4b5008902de1df8e8305fd028614a802280e7008c68882891a2501b66dc82891b95019e00e804580e6005e0368ce48013005c0228055001202dc14780411116030c04d81f301761af403340178012005c00f886a802f005c022809b00aa07cc05b8eb300df0284029831b19b60a546e44017808a030c3b9804503e602dc00b81e901520b742eb8009000e087435b803d013601541248eb30142031c02940179456002443480c3002e0b449e980c9110e005400280bb03be01bc2cb87928193032450d804503e602dc759809b00aa02840298381018e0a7472289f68193030c0378004818f0c7c75c82951991030e11a804481833f3c3a483bf1d3a0bfa033c33f00ce0aba029c0a11a5a0a546704009808a026c0f98009016e35dc6a792ab00ca491474780b91b8219bc060831100a6313420280c314360e0c50940c382ae32fc0d28a54818335dc0b28d4e80a702dc0228d771a9e02a403281f300a60266856818280a7011405b8d771a9e02a46e08065007a01540f98009026607b40aa821100a6070c53d8313062202649a24045816e011486a80a0808b02dca6d89111b821754435812f078204cc0234009816e0b7c0508009008e078c6ee89110526370401b92ef1b2900260f980091aee353c03281650ea100260f980a105be3db400482211e16175c022935905b6293c00b828f1eea035402ec18107c20efa022c2df001208842ea8f0b008a37047ba805d051236e41728db6808b3acc01c805d05ca0a5466d400985be001c0048041008a0a3c75982830bca0b6c666829505c500fe3a8803f05d1) (ReplayFast.packedGroup 6 0x34c00d8609012606f405285a70006019c6088d3b010639449cc824503aa041a001c093057a025400180148047006c6c0800c80370104023800d0036009c0188023013e031c0418049004a013426b800101d603c2026c02501a60032023c049004a003423e80d28083003400d80270062008c04f8049004a024c065920108fa034413c811101f900c600d802505920032013c01b012600340448c1505ee3db40654023801a006c0208049004a034c8af886b220e12047158023001a012423e80e3012609e4088801b08b6009c17b8ed300da3674307803d006202140a282b280630c0c06e4027801a032c095401b8126008c0aa8d77004e0aec149811119f20a940a78657053a35c4027801b0dfd009e6bb800d008e0a7c6ec8049004a03446bd80a902aa008c856829d1a2633f40268027018e065c1bb80310be9009e012800d006a011c0138233250d009e024800d004a034c023862d02aa35dc14e8cfd009a02a48568d1308b6008c6bd8601004e03446e8806f04ca10dc1768c6d00ee1f34205881912c6390c96e4047801a01240128d7701a237446bd80a902aa008c1138d9d008e020c063841b0832103c06990ad00de1204689827100be531402b806b18da179435686b50f8e37046e486d3069a4cc2035cd9d0c160ccc6078c130dd20c046e483252225017e6898d7b04d6141c96e82f3166a344c6bd80271aee008c63687c70f961f4c3d5815f02b24b746e4860b0d6a04949458dd880af182c6bd82df05ce45546e440478816089c0118d7b0c020554013800d009200946bb80d11ba202a406c803d01a611cc856809b00de116c3e784d70c92191c1e980f91bba011c035881924d61f3402f88f903f901260128093004600340de80a50092457c883810f02aa010c02b811d1ba2376422f829d1026089c5618d9c80c3159c044806080930124205800d004a024c0de80a50046374c64e82bb051242b46de8d19054a384414e8dab009e4ccc3ea8795292d01260068025012606f405280830092457c17a4049804a0124049800d037a029408e915f02a9012604981bd001a0124033406b80d63f7c02340ff8046374c17a8289110e36f2071cc8f0512322a05fc6f51b9501ee30a86670506035c003808904410036012800c80bb3e5c92c400d812602fc02e809307aa038c00680bf0206043408b811517960bac03d873501fe042a03dc093017e0f5408b807a822b199c05782a505060a8408a4117896616fc97b8117196d045600a81630d02039a006c09307aa045407285bf021a0a3c05780e3001a011c2cd82010e910456049805d017d03ee05d80e481c7024c08680fb051e0a9401180bf053a038c02781af002a3344675874d0576226a07dc093021a03ec8c78667053a089c0378c990d0d03ee04980bf020603ec34441039822045c5e440fb81260f5430a80bf096604347cb8bcb0d0e21ec39e866501f6348497b80ff83aa007a07dc093022e32dc0ea85bf003d02fe6478c61057a02fc04a40cb821201e406580d30906008c0aa828901f503f6011815505123fac64540cb8222042403c80d30906008c14980cb04f221ac67c40cb80f2042415e80cb01be03f40698483014a457c03180f881fb042403c85bf0c5e03f404184d7040647fc69040cb821201e400080ff014a040c2418e510046020c149915f0195040e08480d281ff000408881091a02341420d80831ca2034a07ecc6f1aae106c6a940c7991e031c6ea40fb90d6322a071cc851b3a045c66440e1a54215e206ec31d1b91032e0aa819708363622063c41b1ba1030e67b80c68147038c05b4093819600960498005002a00949df90bb00f900960498005004a03ec04a887310aa3b84031807d034e0742049c01501261dac2ca942c8127024c03e90bb0029024e04c80a301260252051c099004a03ec0518849018606fc00240c38132421471840a3804a03ec0e087d90009024e02581f525d100967b2802480fb1e74051402588b601f400a8005004a03f404a80630146040c06e80e11c62214c42b91651d16211c0e18093000203fc3ac82370185040e07e808d01fa025403180a3004a001422d807d07b2450407040fd802603f450d8025000a01f41ec94bb148503f600992e9296e27da06ec02500fa0f62012c103002a03f48548005002a009400989f7010614e451e80450b6e214c745882d01b9040e07e8005010614e400a80250b3e025405192e110a6215c416810302ea1aa405a83f3240649ea081c095000a020c29c8015004a040a07ec005010614e400a80250d1e03f404a810381464b8442988571d16211c07fc095034e001403e80152196417c04683730d4a454438f80e70dde08dc16681c30d7a169207ec005002a0094009819481f728dc00980b6801f151421e40038006003a035c00300d5016e001805a81f3000c10f40db8006036a07bc003051903ce0018286813b000c04e40e180060382078c003034103be001826e81db000c5fd40e98006051a073c0031b51038e00180fc81bf000ca2b40cb80062182064c0030b15031e0018cc0818b000c38340c380064b5a044c0030111030600192848177000c0fd40b780062d5205ac00316bd02c6001877a8147000c53e409b90ca09d403740858d661ae418a40798f021104041402d80062dc2012c003004a018c3be80790059)))) (q (q (ReplayFast.packedGroup 5 0x87407a82c717960ec400b800f0036007439c801f048e00ca00fc66502162b5200ec0091f8d006e004801a801f0024007801b8e6a3f1a007c009058e2f2c012801b021606cc007801e803700248c78615000200ec10e825f058e2f2c00b90c515aa199405682b2801b002400080170e32003407a86150112006c13e82c71ff6115c343401b8002003407a803b00120ec430a80230439003e0438fc6801b00241d8800d0012006c919918f0cce0ec4012803124b2003c34080b10122030a007c02507920074082800e803700248c78017004a006c01584e500620e5408280408063002401280da80571c6400b8009231e199c00d86870c2201243a2401b80120a441d8802508e249ac06d800d80d20052005c0090762000401280170c124a6c14892a1231e199c005868708e2003413e835f24d6036c0008025099a01a492f8fe729b1003600080092536463c9508291002e011a005c00900024a6c01f800b0e320024000929b002e00943a2800d01d6036a006c00b0e32005c043874480170024000929b25420a4400b801b24b10026000802503ca000401b80250126005c00680090016120c244847900c200ac066803128a500ae94d851d0056367c2558083009a0af40778c3a809b15c42b78c171836105409e40498b7e0a62023c0d70e6a4962021c0310e9101062d680c50eaa07bc29090f6806b0c1478540318e260052007c3fd002e10cc25590c51d8a1aa42b986130c22003c07640278126028c0ec879a802f009400b40199baa02846734017806a16642cd802721ae005c25985950ac6024c0698031010624441478041253601d43db80e5017600640584041812600c404180d30966435c2a48441087a025c1fe806f00aa044c02983411d6500d62cd80270e7a0094069887a8063131c1e240278b36009c2cd8031001a0a5a018c5950b36009406980eb01d1009e39e800d24b1005e01380b90062353c2cc859b21ae009c018801701722444000873b006a04e405c80e4806b02e40648a3305fe061c0724031804e02e439e873f0002496430a929b03361aba00bc031004e02e400b40278b36009c06980350b36009c069873d000204d407f4035800204d470940318e7a384a013c0250b36009c488805d1f8d009e2ca859b0e7a005c2748cd101be025c00040238116016200dd18f1a9e035c747866702cd00660ed8e36801b00940694001801a006c00080430912184c1f7801901aa3f9405380ab0d122fb406780f6800300940068093004606f4052807922be006c3048027000200c415e8095002a018c02d8ec301e500c660a8c111a7609140ea80ba804f00340118079006a) (ReplayFast.packedGroup 4 0x87494d8019024e0a3c003803d004a005c04380810dea00e4399918d006a023c01192b120ca03ea005c0030012353c30c8003002e010a004c009015200040128f4c8013000c0b580070002009400b80c100121c4c0144009800635dc0038001004a1c9c058800904d2309409182fd1d22037c4938f752736374403984f7166a05746e44009800e030400080031aee4a6c0b58007004a005c028833e800f000c00b87470e32001c73494da800f2444001c093001200340078667050602bc05e8003001e003433382830166001c747800b0012000401280170e6a006c07a8615043a01ec0448f970a3e13bc03f810080370a440704003801e00343338283000e00240008025002e169c00d873501ae13c41488615043a066c12f81710006302200dc0170002003400785470b8a06440c385a70016002435786110e6e035c3068238801f00247e387390e6a0024007825b231e1854000819b0076087407a82c71796005c00d82470cca15e456a844f003a025c022401d8012463c30a80010336002c08c80250039006e39c8009231e1854000819b00160464012801b003b318c00180be80370024007825b231e1854000803b043a0ec401280170036008401387db012e078200dc009231e1854000803b01020872007c009231e1854000819b0076)) (q (ReplayFast.packedGroup 2 0x1f400580130555000603e800b06f6005400180990672012c1cb8001032237b2005c093001602dc00180710059002e0498003005a01f404a800b065e1ef2005c07d034e05d400a9125039650f405a4009821202ea003c5af072e0094073868f0d520272001c0030012353c000800b03363acc03282210112) (q (ReplayFast.packedGroup 1 0xe00a80010736018c0e4801116f90006000800500060024016920b10a63a2c03e80152196001c04640098006000403e80990126002402540018002) (ReplayFast.packedGroup 0 0x1039200440018013005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31030 : (runProg 6 (evenMask 217) (s31030,get4 s31030 0) p31030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h76 h78 h87 h88 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s31030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5078 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z6384,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3854,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1084 87),Z5276,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1984,(R Z6794 u88 88),Z1984,Z1984⟩,Z2777⟩,⟨⟨(R u87 Z343 87),(R (R Z4237 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1337,(R (R Z5621 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2203,(R (R Z7138 u30 30) u94 94),Z2203,Z2203⟩,Z3105⟩,⟨⟨(R u107 Z556 107),(R (R Z4719 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1584 27),(R (R Z5807 u56 56) u120 120),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2332 45),(R (R Z7435 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z934 u86 86),(R Z5148 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1858,(R Z6486 u88 88),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1188 87),Z5341,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,(R (R Z6852 u30 30) u94 94),Z2020,Z2020⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z375 u16 16),Z4452,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1366 27),Z5711,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2234 107),(R Z7294 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u76 Z616 76),Z4786,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1630,(R (R Z5858 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7511 u64 64) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R Z5178 u78 78),Z996,Z996⟩,⟨Z1886,(R (R Z6585 u30 30) u94 94),Z1886,Z1886⟩,(R u60 Z2643 60)⟩,⟨⟨Z262,Z4020,Z262,Z262⟩,⟨(R (R Z1226 u23 23) u56 56),Z5376,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2060,(R (R Z6931 u16 16) u64 64),Z2060,Z2060⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z403 u88 88),Z4566,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u60 Z1431 60),(R (R Z5749 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2270 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3205⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4855 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6037 u16 16),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨Z2482,(R (R Z7601 u30 30) u94 94),Z2482,Z2482⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z5242,Z1019,Z1019⟩,⟨Z1956,(R (R Z6722 u30 30) u94 94),Z1956,Z1956⟩,(R u113 Z2708 113)⟩,⟨⟨Z309,(R Z4154 u78 78),Z309,Z309⟩,⟨Z1309,Z5600,Z1309,Z1309⟩,⟨Z2097,(R (R Z7001 u30 30) u94 94),Z2097,Z2097⟩,Z2992⟩,⟨⟨(R u76 Z488 76),Z4648,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1507,Z5772,Z1507,Z1507⟩,⟨(R u109 Z2315 109),(R Z7371 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3258⟩,⟨⟨Z774,(R (R Z4894 u56 56) u120 120),Z774,Z774⟩,⟨Z1774,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z6450 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z179,Z3861,Z179,Z179⟩,⟨(R u22 Z1099 22),(R (R Z5288 u56 56) u120 120),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1988,(R Z6805 u64 64),Z1988,Z1988⟩,(R (R Z2784 u86 86) u120 120)⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨Z1347,Z5638,Z1347,Z1347⟩,⟨(R u43 Z2210 43),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u76 Z603 76),(R Z4757 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u87 Z1600 87),(R (R Z5824 u56 56) u120 120),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2336 45),(R (R Z7454 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z968 87),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1863,(R (R Z6534 u30 30) u94 94),Z1863,Z1863⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),Z5345,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2043,(R (R Z6892 u30 30) u94 94),Z2043,Z2043⟩,(R u87 Z2833 87)⟩,⟨⟨Z381,Z4466,Z381,Z381⟩,⟨(R (R u27 Z1382 27) u59 59),(R (R Z5721 u56 56) u120 120),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u107 Z2238 107),(R Z7302 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 Z628 45),Z4797,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5865 u56 56) u120 120),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7531 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R Z5186 u78 78),Z1000,Z1000⟩,⟨Z1890,(R (R Z6590 u30 30) u94 94),Z1890,Z1890⟩,Z2670⟩,⟨⟨Z277,Z4042,Z277,Z277⟩,⟨(R u27 Z1267 27),Z5381,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R Z2072 u56 56),(R (R Z6950 u30 30) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z437 65),(R (R Z4573 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1456 76),(R (R Z5757 u56 56) u120 120),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7351 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z724,Z4860,Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6066 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2486,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2486,Z2486⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z1029,Z5258,Z1029,Z1029⟩,⟨Z1965,(R Z6764 u16 16),Z1965,Z1965⟩,(R u113 Z2718 113)⟩,⟨⟨Z328,(R Z4170 u78 78),Z328,Z328⟩,⟨Z1316,(R (R Z5604 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2101 u120 120),(R (R Z7005 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u76 Z500 76),(R (R Z4680 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1514 u94 94),Z5777,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2320 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩,⟨⟨(R u76 Z809 76),Z4903,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1779,(R (R Z6289 u16 16) u64 64),Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R (R Z5123 u56 56) u78 78) u120 120),Z907,Z907⟩,⟨Z1843,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1843,Z1843⟩,⟨(R u113 Z2553 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3866,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u22 Z1107 22),Z5301,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1992,(R Z6824 u88 88),Z1992,Z1992⟩,Z2801⟩,⟨⟨Z359,(R (R Z4298 u56 56) u120 120),Z359,Z359⟩,⟨(R Z1354 u94 94),Z5645,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7218 u30 30) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u87 Z1607 87),(R (R Z5834 u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),(R (R Z7458 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z986 u91 91),(R Z5163 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1876,(R (R Z6570 u30 30) u94 94),Z1876,Z1876⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z233 65),Z3970,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5350,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2048,(R Z6917 u16 16),Z2048,Z2048⟩,(R u113 Z2921 113)⟩,⟨⟨Z388,Z4534,Z388,Z388⟩,⟨(R (R u27 Z1386 27) u59 59),Z5736,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2242,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2242,Z2242⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),Z4829,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R Z2457 u16 16),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,Z5197,Z1004,Z1004⟩,⟨(R u109 Z1924 109),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R Z296 u86 86),(R Z4122 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1290,(R (R Z5399 u56 56) u120 120),Z1290,Z1290⟩,⟨Z2080,(R (R (R Z6973 u30 30) u88 88) u94 94),Z2080,Z2080⟩,Z2965⟩,⟨⟨Z459,Z4582,Z459,Z459⟩,⟨(R Z1487 u30 30),Z5762,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2306 45),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z749 u16 16),Z4866,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1749,(R Z6186 u88 88),Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨(R Z1036 u88 88),Z5266,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1972,(R Z6773 u16 16),Z1972,Z1972⟩,(R u113 Z2726 113)⟩,⟨⟨(R u87 Z332 87),(R Z4182 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1323,Z5609,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7012,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z512,(R (R Z4696 u56 56) u120 120),Z512,Z512⟩,⟨Z1518,(R (R Z5784 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R (R Z7402 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3306⟩,⟨⟨Z813,(R Z5063 u78 78),Z813,Z813⟩,⟨Z1784,(R (R Z6314 u30 30) u94 94),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R (R Z7735 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z930 u86 86),(R Z5143 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1852,(R Z6468 u88 88),Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,Z3875,Z190,Z190⟩,⟨(R (R u22 Z1121 22) u30 30),Z5306,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z1996,(R (R Z6848 u30 30) u94 94),Z1996,Z1996⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z366,Z4432,Z366,Z366⟩,⟨(R Z1359 u94 94),Z5652,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z7259 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u76 Z612 76),Z4779,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1614,(R (R Z5848 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2361 109),(R (R Z7492 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,(R Z5170 u78 78),Z992,Z992⟩,⟨Z1881,(R (R Z6576 u30 30) u94 94),Z1881,Z1881⟩,Z2628⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,⟨(R u22 Z1212 22),Z5368,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2053,(R Z6924 u16 16),Z2053,Z2053⟩,(R u113 Z2937 113)⟩,⟨⟨Z397,Z4546,Z397,Z397⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z5743 u56 56) u120 120),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2247 43),(R (R Z7333 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3195⟩,⟨⟨(R u109 Z664 109),Z4837,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5994 u30 30) u94 94),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨Z2475,(R (R Z7588 u30 30) u94 94),Z2475,Z2475⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R (R Z5204 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1939,Z6694,Z1939,Z1939⟩,(R u49 Z2686 49)⟩,⟨⟨Z300,(R Z4146 u78 78),Z300,Z300⟩,⟨(R Z1304 u91 91),Z5410,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2088,(R Z6980 u88 88),Z2088,Z2088⟩,Z2982⟩,⟨⟨(R Z480 u12 12),Z4616,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1492,Z5767,Z1492,Z1492⟩,⟨(R u45 Z2311 45),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3242⟩,⟨⟨Z755,Z4878,Z755,Z755⟩,⟨Z1768,(R Z6236 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3517⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3823,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1041 u88 88),Z5271,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1979,(R Z6781 u88 88),Z1979,Z1979⟩,Z2751⟩,⟨⟨(R u87 Z336 87),Z4204,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1330 u30 30),(R (R Z5613 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2176,(R (R Z7073 u30 30) u94 94),Z2176,Z2176⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4714 u56 56) u120 120),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1576,(R (R Z5798 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2328 109),(R Z7424 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z823,(R Z5071 u78 78),Z823,Z823⟩,⟨(R u43 Z1802 43),(R Z6354 u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5083 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R Z6400 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3858,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1093 u86 86),Z5280,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1985,Z6796,Z1985,Z1985⟩,(R Z2781 u120 120)⟩,⟨⟨(R u87 Z345 87),(R (R Z4238 u56 56) u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1341,(R (R Z5628 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2204,(R (R Z7139 u30 30) u94 94),Z2204,Z2204⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z597 76),(R (R Z4720 u56 56) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u27 Z1585 27),(R (R Z5812 u56 56) u120 120),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2333 45),(R (R Z7444 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R Z5149 u78 78),Z936,Z936⟩,⟨Z1859,(R (R Z6490 u64 64) u88 88),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1189 87),Z5342,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2021,Z2021⟩,Z2830⟩,⟨⟨(R Z377 u16 16),(R (R Z4454 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1371 27),(R (R Z5713 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2235 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z617 76),Z4788,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5859 u56 56) u120 120),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7522 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R (R (R Z5179 u56 56) u78 78) u120 120),Z997,Z997⟩,⟨Z1887,(R (R Z6586 u30 30) u94 94),Z1887,Z1887⟩,(R u60 Z2648 60)⟩,⟨⟨(R u22 Z263 22),Z4032,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1254,Z5377,Z1254,Z1254⟩,⟨Z2062,(R (R Z6937 u30 30) u94 94),Z2062,Z2062⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z404 u88 88),Z4568,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1450,Z5753,Z1450,Z1450⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4857,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6046,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R (R Z7603 u30 30) u94 94),Z2483,Z2483⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z5243 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1959,Z6726,Z1959,Z1959⟩,(R u113 Z2712 113)⟩,⟨⟨Z315,(R Z4160 u78 78),Z315,Z315⟩,⟨Z1310,Z5601,Z1310,Z1310⟩,⟨(R Z2098 u120 120),(R (R Z7002 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u76 Z489 76),(R (R Z4660 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1509,Z5773,Z1509,Z1509⟩,⟨(R u109 Z2316 109),(R Z7383 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3260⟩,⟨⟨Z775,Z4896,Z775,Z775⟩,⟨Z1775,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5116 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z6454 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3862,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u22 Z1101 22),Z5291,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1989,(R (R Z6809 u30 30) u94 94),Z1989,Z1989⟩,(R Z2785 u86 86)⟩,⟨⟨Z354,Z4248,Z354,Z354⟩,⟨Z1348,(R (R Z5639 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u43 Z2212 43),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u76 Z604 76),(R Z4758 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1601,(R (R Z5828 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u45 Z2337 45),(R (R Z7455 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z969 87),(R Z5156 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1866,(R (R Z6536 u30 30) u94 94),Z1866,Z1866⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),Z5346,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,(R Z2834 u120 120)⟩,⟨⟨Z383,Z4468,Z383,Z383⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R Z5728 u56 56) u120 120),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2239 107),(R Z7303 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z631 45),Z4798,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5871 u56 56) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7533 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z1001,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨(R u45 Z1892 45),(R (R Z6594 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z286,Z4044,Z286,Z286⟩,⟨Z1279,Z5384,Z1279,Z1279⟩,⟨Z2076,Z6954,Z2076,Z2076⟩,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4574 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5759,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z7352 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z746 u16 16),Z4861,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6068 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1030,Z5262,Z1030,Z1030⟩,⟨Z1967,(R (R Z6767 u16 16) u88 88),Z1967,Z1967⟩,(R u113 Z2719 113)⟩,⟨⟨(R u87 Z329 87),(R Z4172 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1317,Z5606,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7006 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2997⟩,⟨⟨(R u76 Z501 76),Z4688,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1515 u94 94),Z5778,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3293⟩,⟨⟨(R u76 Z810 76),(R Z5057 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1780,Z6296,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,(R Z5126 u78 78),Z923,Z923⟩,⟨Z1847,(R (R (R Z6459 u30 30) u88 88) u94 94),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3868,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u22 Z1108 22),Z5302,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1993,(R (R Z6828 u64 64) u88 88),Z1993,Z1993⟩,Z2804⟩,⟨⟨Z360,(R (R Z4300 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1355 u94 94),Z5646,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2226 107),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z609 76),Z4768,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1608,Z5838,Z1608,Z1608⟩,⟨(R u109 Z2357 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z5166 u78 78),Z989,Z989⟩,⟨Z1877,(R (R Z6572 u30 30) u94 94),Z1877,Z1877⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z237 65),(R Z3978 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5351,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2049,(R Z6919 u16 16),Z2049,Z2049⟩,(R u113 Z2924 113)⟩,⟨⟨Z390,Z4536,Z390,Z390⟩,⟨Z1413,Z5738,Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z7314 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3185⟩,⟨⟨(R u109 Z659 109),Z4833,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1661,(R Z5982 u88 88),Z1661,Z1661⟩,⟨(R (R Z2458 u16 16) u64 64),Z7557,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,Z5198,Z1005,Z1005⟩,⟨(R u109 Z1925 109),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4124 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1299,Z5403,Z1299,Z1299⟩,⟨Z2082,(R Z6975 u88 88),Z2082,Z2082⟩,Z2971⟩,⟨⟨Z466,Z4584,Z466,Z466⟩,⟨(R Z1488 u30 30),Z5763,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2307 45),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z750,Z4867,Z750,Z750⟩,⟨Z1754,(R (R Z6198 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3800,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1037 u88 88),Z5267,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1973,(R Z6774 u16 16),Z1973,Z1973⟩,Z2731⟩,⟨⟨Z333,(R Z4184 u78 78),Z333,Z333⟩,⟨Z1327,Z5610,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7026 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4704,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1572,(R (R Z5785 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z7406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u76 Z820 76),(R Z5067 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u43 Z1789 43),(R (R Z6316 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R (R Z7736 u30 30) u94 94),Z2522,Z2522⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z931 u86 86),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1853,(R Z6470 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),(R (R Z5308 u56 56) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2006,(R (R Z6849 u30 30) u94 94),Z2006,Z2006⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z369,Z4436,Z369,Z369⟩,⟨(R u27 Z1361 27),Z5708,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2230 107),(R (R Z7261 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z613 76),(R (R Z4780 u56 56) u120 120),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u87 Z1618 87),(R (R Z5849 u56 56) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2363 109),(R Z7502 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,(R Z5173 u78 78),Z993,Z993⟩,⟨Z1882,(R (R Z6578 u30 30) u94 94),Z1882,Z1882⟩,(R u60 Z2636 60)⟩,⟨⟨Z256,Z4008,Z256,Z256⟩,⟨(R u22 Z1213 22),(R (R Z5369 u56 56) u120 120),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2054,(R Z6925 u16 16),Z2054,Z2054⟩,Z2942⟩,⟨⟨(R Z400 u88 88),Z4556,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5745,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3196⟩,⟨⟨(R Z665 u78 78),Z4849,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1674 u94 94),(R (R Z5996 u30 30) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2477,(R (R Z7598 u30 30) u94 94),Z2477,Z2477⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,Z5206,Z1009,Z1009⟩,⟨Z1943,Z6713,Z1943,Z1943⟩,(R u49 Z2693 49)⟩,⟨⟨Z302,(R Z4148 u78 78),Z302,Z302⟩,⟨Z1305,(R (R Z5413 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2090,(R (R Z6983 u30 30) u94 94),Z2090,Z2090⟩,Z2989⟩,⟨⟨(R Z483 u12 12),Z4620,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1503,Z5768,Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3244⟩,⟨⟨Z758,(R (R Z4879 u56 56) u120 120),Z758,Z758⟩,⟨Z1770,(R Z6240 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3825,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1068 u23 23),Z5272,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1981,(R (R Z6784 u30 30) u94 94),Z1981,Z1981⟩,(R u22 Z2754 22)⟩,⟨⟨(R u87 Z340 87),Z4214,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1333 u30 30),Z5615,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2177,(R (R Z7098 u30 30) u94 94),Z2177,Z2177⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4716 u56 56) u120 120),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u27 Z1578 27),Z5801,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2329,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2329,Z2329⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z827 u78 78),(R Z5072 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1807,(R Z6356 u88 88),Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z7742,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6414 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z177,Z3859,Z177,Z177⟩,⟨(R u22 Z1096 22),(R (R Z5281 u56 56) u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1986,(R (R Z6797 u30 30) u94 94),Z1986,Z1986⟩,(R (R Z2782 u86 86) u120 120)⟩,⟨⟨(R u87 Z346 87),(R (R Z4239 u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1342,Z5630,Z1342,Z1342⟩,⟨Z2205,(R (R Z7140 u30 30) u94 94),Z2205,Z2205⟩,(R u45 Z3111 45)⟩,⟨⟨(R u76 Z599 76),Z4730,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1588,(R (R Z5813 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z7448,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z944 27),(R Z5151 u78 78),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1861,(R (R Z6492 u64 64) u88 88),Z1861,Z1861⟩,⟨(R u49 Z2591 49),Z7828,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),Z5343,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,Z6863,Z2032,Z2032⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z378 u16 16),(R (R Z4456 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1374 27),Z5715,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 Z2236 107),(R Z7297 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3153⟩,⟨⟨Z618,Z4789,Z618,Z618⟩,⟨(R (R Z1647 u30 30) u64 64),Z5862,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7526,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R (R (R Z5183 u56 56) u78 78) u120 120),Z998,Z998⟩,⟨Z1888,(R (R Z6587 u30 30) u94 94),Z1888,Z1888⟩,(R Z2651 u56 56)⟩,⟨⟨(R u22 Z267 22),(R (R Z4034 u56 56) u120 120),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u27 Z1255 27),(R (R Z5378 u56 56) u120 120),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2064,(R Z6947 u88 88),Z2064,Z2064⟩,Z2952⟩,⟨⟨(R Z405 u88 88),Z4570,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u76 Z1451 76),Z5754,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u107 Z2273 107),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z696 u30 30),Z4858,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6058,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2484,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2484,Z2484⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,Z5245,Z1024,Z1024⟩,⟨Z1962,(R Z6736 u88 88),Z1962,Z1962⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z321 u23 23),(R Z4166 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1311,Z5602,Z1311,Z1311⟩,⟨(R Z2099 u120 120),(R (R Z7003 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z2994 u124 124)⟩,⟨⟨Z495,Z4676,Z495,Z495⟩,⟨Z1510,Z5774,Z1510,Z1510⟩,⟨(R u109 Z2317 109),(R Z7390 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3261⟩,⟨⟨Z776,(R (R Z4899 u56 56) u120 120),Z776,Z776⟩,⟨Z1776,(R Z6276 u16 16),Z1776,Z1776⟩,⟨(R u113 Z2515 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5117 u78 78),Z883,Z883⟩,⟨Z1840,(R Z6456 u88 88),Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3863,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u22 Z1102 22),(R (R Z5294 u56 56) u120 120),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1990,(R Z6819 u88 88),Z1990,Z1990⟩,(R (R Z2786 u86 86) u120 120)⟩,⟨⟨Z356,Z4293,Z356,Z356⟩,⟨Z1349,Z5642,Z1349,Z1349⟩,⟨(R u43 Z2214 43),(R Z7182 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z605 76),(R Z4759 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1602,Z5830,Z1602,Z1602⟩,⟨(R u45 Z2338 45),(R (R Z7456 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,(R Z5157 u78 78),Z972,Z972⟩,⟨Z1869,Z6552,Z1869,Z1869⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),Z5347,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2046,(R Z6905 u88 88),Z2046,Z2046⟩,Z2893⟩,⟨⟨Z384,Z4514,Z384,Z384⟩,⟨(R (R u27 Z1384 27) u59 59),Z5730,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2240 107),(R (R Z7306 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z633 45),Z4827,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5968 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7535 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨(R u45 Z1905 45),(R (R Z6596 u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4046,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1286,(R (R Z5386 u56 56) u120 120),Z1286,Z1286⟩,⟨Z2077,(R (R Z6962 u30 30) u94 94),Z2077,Z2077⟩,(R u60 Z2961 60)⟩,⟨⟨(R u65 Z449 65),(R (R Z4575 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,Z5760,Z1466,Z1466⟩,⟨(R u45 Z2300 45),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨(R Z747 u16 16),Z4862,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,Z6094,Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R Z7647 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩⟩,⟨⟨⟨Z148,Z3794,Z148,Z148⟩,⟨Z1031,Z5263,Z1031,Z1031⟩,⟨Z1968,(R Z6769 u16 16),Z1968,Z1968⟩,(R u113 Z2720 113)⟩,⟨⟨Z330,(R (R (R Z4174 u56 56) u78 78) u120 120),Z330,Z330⟩,⟨Z1321,Z5607,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7007 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z505,Z4692,Z505,Z505⟩,⟨(R Z1516 u94 94),(R (R Z5779 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7399 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3294⟩,⟨⟨Z811,(R Z5060 u78 78),Z811,Z811⟩,⟨Z1781,(R Z6304 u88 88),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R Z5138 u78 78),Z924,Z924⟩,⟨Z1849,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,Z3873,Z186,Z186⟩,⟨(R u22 Z1111 22),(R (R Z5303 u56 56) u120 120),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1994,(R (R Z6839 u30 30) u94 94),Z1994,Z1994⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z363,Z4426,Z363,Z363⟩,⟨(R Z1356 u94 94),(R (R Z5648 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z7239 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u76 Z610 76),Z4771,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u87 Z1612 87),(R (R Z5839 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2358 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R Z5167 u78 78),Z990,Z990⟩,⟨Z1879,(R (R Z6573 u30 30) u94 94),Z1879,Z1879⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z239 65),(R Z3980 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5363,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2050,(R (R Z6920 u16 16) u88 88),Z2050,Z2050⟩,(R u113 Z2928 113)⟩,⟨⟨Z392,(R (R Z4538 u56 56) u120 120),Z392,Z392⟩,⟨(R u27 Z1414 27),(R (R Z5739 u56 56) u120 120),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2244 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3186⟩,⟨⟨(R u109 Z660 109),(R (R Z4834 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1670,(R Z5984 u88 88),Z1670,Z1670⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7569 u30 30) u88 88) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1006,Z5202,Z1006,Z1006⟩,⟨(R u109 Z1931 109),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2681⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4138 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1301 u91 91),(R (R Z5404 u56 56) u120 120),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2084,(R Z6976 u88 88),Z2084,Z2084⟩,Z2978⟩,⟨⟨Z477,Z4588,Z477,Z477⟩,⟨(R Z1489 u30 30),(R (R Z5764 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3238⟩,⟨⟨Z752,(R (R Z4872 u56 56) u120 120),Z752,Z752⟩,⟨Z1755,(R (R Z6200 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩⟩,⟨⟨⟨Z164,Z3811,Z164,Z164⟩,⟨(R Z1038 u88 88),Z5269,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,(R (R Z6778 u16 16) u64 64),Z1975,Z1975⟩,Z2734⟩,⟨⟨(R u87 Z334 87),(R Z4186 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1328 u30 30),Z5611,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2155,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2155,Z2155⟩,(R u60 Z3067 60)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4706,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1573 27),Z5788,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2326 109),(R Z7410 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u76 Z821 76),(R Z5068 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u43 Z1792 43),Z6332,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u86 86),(R Z5146 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1856,(R Z6474 u88 88),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R Z7792 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1186 87),(R (R Z5309 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,(R (R Z6850 u30 30) u94 94),Z2017,Z2017⟩,Z2827⟩,⟨⟨Z372,Z4448,Z372,Z372⟩,⟨(R u27 Z1362 27),Z5709,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2232 107),(R (R Z7263 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z614 76),Z4782,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1621 u91 91),(R (R Z5853 u56 56) u120 120),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R Z2381 u78 78),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z994,(R (R (R Z5174 u56 56) u78 78) u120 120),Z994,Z994⟩,⟨Z1884,(R (R Z6580 u30 30) u94 94),Z1884,Z1884⟩,(R u60 Z2637 60)⟩,⟨⟨Z258,Z4010,Z258,Z258⟩,⟨(R u22 Z1215 22),Z5371,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2056,(R Z6926 u16 16),Z2056,Z2056⟩,Z2946⟩,⟨⟨Z401,Z4558,Z401,Z401⟩,⟨(R u60 Z1426 60),Z5746,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7337 u16 16) u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3198⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4851,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6028 u64 64),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2480,(R (R Z7599 u30 30) u94 94),Z2480,Z2480⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,Z5207,Z1017,Z1017⟩,⟨Z1953,Z6717,Z1953,Z1953⟩,(R u49 Z2694 49)⟩,⟨⟨Z304,(R Z4150 u78 78),Z304,Z304⟩,⟨(R Z1306 u91 91),(R (R Z5414 u56 56) u120 120),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2093,Z6988,Z2093,Z2093⟩,Z2990⟩,⟨⟨Z484,Z4632,Z484,Z484⟩,⟨Z1504,Z5769,Z1504,Z1504⟩,⟨(R u109 Z2313 109),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3246⟩,⟨⟨Z772,(R (R Z4885 u56 56) u120 120),Z772,Z772⟩,⟨Z1771,(R (R Z6248 u16 16) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3830,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u87 Z1082 87),(R (R Z5273 u56 56) u120 120),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1982,Z6788,Z1982,Z1982⟩,(R Z2755 u56 56)⟩,⟨⟨Z341,Z4216,Z341,Z341⟩,⟨Z1335,Z5616,Z1335,Z1335⟩,⟨Z2178,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2178,Z2178⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4717 u56 56) u120 120),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u27 Z1579 27),(R (R Z5803 u56 56) u120 120),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2330 45),(R Z7429 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5075 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z6364,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R (R Z7771 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5086 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z6416 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3860,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u22 Z1098 22),Z5287,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1987,Z6801,Z1987,Z1987⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨Z348,(R (R Z4240 u56 56) u120 120),Z348,Z348⟩,⟨Z1343,(R (R Z5634 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2206,(R (R Z7141 u30 30) u94 94),Z2206,Z2206⟩,(R u45 Z3113 45)⟩,⟨⟨(R u76 Z602 76),Z4732,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u27 Z1591 27),(R (R Z5819 u56 56) u120 120),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2335 45),(R (R Z7453 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u23 23),(R Z5152 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,(R (R Z6498 u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),Z5344,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2041,(R Z6889 u88 88),Z2041,Z2041⟩,(R u87 Z2832 87)⟩,⟨⟨Z380,Z4464,Z380,Z380⟩,⟨(R u27 Z1377 27),Z5716,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u107 Z2237 107),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3158⟩,⟨⟨(R u45 Z622 45),(R (R Z4795 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5864 u56 56) u120 120),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7527,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z5185 u78 78),Z999,Z999⟩,⟨Z1889,(R (R Z6588 u30 30) u94 94),Z1889,Z1889⟩,Z2664⟩,⟨⟨Z269,(R (R Z4036 u56 56) u120 120),Z269,Z269⟩,⟨(R u27 Z1266 27),Z5380,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2067,Z6948,Z2067,Z2067⟩,(R u60 Z2958 60)⟩,⟨⟨(R u1 Z414 1),Z4572,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1453 76),Z5755,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7347 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4859,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6062,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2485,(R Z7622 u64 64),Z2485,Z2485⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5246,Z1025,Z1025⟩,⟨Z1964,(R (R Z6739 u30 30) u94 94),Z1964,Z1964⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z323 u23 23),(R Z4168 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1315,Z5603,Z1315,Z1315⟩,⟨(R Z2100 u120 120),(R (R Z7004 u30 30) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u76 Z499 76),(R (R Z4678 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1513 u94 94),(R (R Z5775 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3262⟩,⟨⟨(R u76 Z808 76),(R (R Z4900 u56 56) u120 120),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1778,(R Z6285 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z894 22),(R Z5122 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1841,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3864,Z183,Z183⟩,⟨(R u22 Z1105 22),(R (R Z5299 u56 56) u120 120),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1991,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1991,Z1991⟩,Z2787⟩,⟨⟨Z357,Z4295,Z357,Z357⟩,⟨Z1353,(R (R Z5643 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u43 Z2223 43),(R (R Z7193 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u76 Z607 76),(R Z4763 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u87 Z1606 87),(R (R Z5833 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2339 45),(R (R Z7457 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z981 87),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1875,Z6554,Z1875,Z1875⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5348 u56 56) u120 120),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2047,(R (R Z6908 u30 30) u94 94),Z2047,Z2047⟩,(R u49 Z2902 49)⟩,⟨⟨Z386,Z4516,Z386,Z386⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z5734 u56 56) u120 120),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2241 107),(R (R Z7308 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z634 45),Z4828,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨Z2435,(R (R Z7537 u30 30) u94 94),Z2435,Z2435⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z5195,Z1003,Z1003⟩,⟨(R u109 Z1918 109),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2677 u120 120)⟩,⟨⟨(R Z295 u78 78),Z4048,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1287,(R (R Z5393 u56 56) u120 120),Z1287,Z1287⟩,⟨Z2079,(R Z6972 u88 88),Z2079,Z2079⟩,(R u60 Z2962 60)⟩,⟨⟨Z455,(R (R Z4576 u56 56) u120 120),Z455,Z455⟩,⟨Z1477,Z5761,Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R Z7357 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4864 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R (R Z6134 u30 30) u94 94),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩⟩,⟨⟨⟨Z154,Z3795,Z154,Z154⟩,⟨Z1035,(R (R Z5264 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1970,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1970,Z1970⟩,(R u113 Z2725 113)⟩,⟨⟨Z331,(R (R (R Z4176 u56 56) u78 78) u120 120),Z331,Z331⟩,⟨Z1322,Z5608,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z510 u78 78),(R (R Z4694 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1517 u94 94),Z5782,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),Z7401,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3300⟩,⟨⟨Z812,(R Z5062 u78 78),Z812,Z812⟩,⟨Z1782,Z6312,Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R (R Z7734 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,(R Z5142 u78 78),Z929,Z929⟩,⟨Z1850,(R Z6466 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3874,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u22 Z1114 22),Z5305,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1995,Z6843,Z1995,Z1995⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z365,Z4430,Z365,Z365⟩,⟨(R Z1358 u94 94),(R (R Z5649 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z7248 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u76 Z611 76),Z4773,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u87 Z1613 87),(R (R Z5843 u56 56) u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2360 109),(R Z7478 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,(R (R (R Z5168 u56 56) u78 78) u120 120),Z991,Z991⟩,⟨Z1880,(R (R Z6574 u30 30) u94 94),Z1880,Z1880⟩,Z2626⟩,⟨⟨Z244,Z3998,Z244,Z244⟩,⟨(R (R u87 Z1199 87) u88 88),Z5367,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2051,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2051,Z2051⟩,(R u113 Z2934 113)⟩,⟨⟨Z394,(R (R Z4540 u56 56) u120 120),Z394,Z394⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5741,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3189⟩,⟨⟨(R u109 Z663 109),Z4836,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5992,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7579 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1007,Z5203,Z1007,Z1007⟩,⟨(R u109 Z1936 109),(R Z6688 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4140 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1302 u91 91),(R (R Z5408 u56 56) u120 120),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2086,(R Z6977 u88 88),Z2086,Z2086⟩,Z2979⟩,⟨⟨Z478,(R (R Z4608 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1490 u30 30),Z5766,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3241⟩,⟨⟨Z753,Z4874,Z753,Z753⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3818,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1040 u88 88),Z5270,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1976,Z6779,Z1976,Z1976⟩,Z2742⟩,⟨⟨Z335,(R Z4188 u78 78),Z335,Z335⟩,⟨(R Z1329 u30 30),Z5612,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2175,(R Z7066 u16 16),Z2175,Z2175⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4708,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1575,(R (R Z5792 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u76 Z822 76),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u43 Z1801 43),(R Z6348 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),(R (R Z7739 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,(R Z5147 u78 78),Z933,Z933⟩,⟨Z1857,(R Z6476 u88 88),Z1857,Z1857⟩,⟨(R u49 Z2578 49),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),Z5312,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,(R (R Z6851 u30 30) u94 94),Z2018,Z2018⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z374 u16 16),Z4450,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u27 Z1365 27),Z5710,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2233 107),(R Z7282 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u76 Z615 76),Z4783,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1625,Z5855,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7507 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R Z5176 u78 78),Z995,Z995⟩,⟨Z1885,(R (R Z6582 u30 30) u94 94),Z1885,Z1885⟩,(R u60 Z2642 60)⟩,⟨⟨(R u22 Z261 22),Z4012,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1218,Z5372,Z1218,Z1218⟩,⟨Z2058,(R Z6928 u16 16),Z2058,Z2058⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z402 u88 88),Z4560,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u60 Z1428 60),(R (R Z5748 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2269 107),(R (R Z7338 u16 16) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3201⟩,⟨⟨(R Z693 u16 16),Z4854,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1676 u88 88),Z6034,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2481,(R (R Z7600 u30 30) u94 94),Z2481,Z2481⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z5241,Z1018,Z1018⟩,⟨Z1955,(R Z6719 u88 88),Z1955,Z1955⟩,(R u49 Z2700 49)⟩,⟨⟨Z305,(R Z4152 u78 78),Z305,Z305⟩,⟨Z1307,Z5598,Z1307,Z1307⟩,⟨(R Z2096 u120 120),(R (R Z6992 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2991⟩,⟨⟨(R Z485 u12 12),(R (R Z4636 u56 56) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1506,(R (R Z5770 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3255⟩,⟨⟨Z773,(R (R Z4890 u56 56) u120 120),Z773,Z773⟩,⟨Z1772,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z7674 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3547⟩⟩,⟨⟨⟨Z173,Z3848,Z173,Z173⟩,⟨(R u87 Z1083 87),Z5275,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1983,(R Z6792 u64 64),Z1983,Z1983⟩,Z2768⟩,⟨⟨(R u87 Z342 87),Z4224,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1336,Z5620,Z1336,Z1336⟩,⟨Z2202,(R Z7112 u88 88),Z2202,Z2202⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z4718 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1582,Z5805,Z1582,Z1582⟩,⟨(R u45 Z2331 45),(R (R Z7433 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5077 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z6366 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R (R Z7772 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31030 ok31030)
