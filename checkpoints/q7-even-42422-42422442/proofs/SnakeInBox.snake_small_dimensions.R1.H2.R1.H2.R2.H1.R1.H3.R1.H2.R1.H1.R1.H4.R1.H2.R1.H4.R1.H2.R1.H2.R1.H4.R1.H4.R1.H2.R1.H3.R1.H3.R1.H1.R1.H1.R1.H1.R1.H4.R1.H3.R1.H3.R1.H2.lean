import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27092 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 783713200473751582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638576115755) (lf 1080969471201968192) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876069) (lf 8560226080294565445652) (lf 1876069) (lf 1876069)) (lf 141304358969585)) (node (node (lf 1302679) (lf 1116979577060327454) (lf 1302679) (lf 1302679)) (node (lf 11806208975238779568176) (lf 9298276019115222040654) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104396091621) (lf 855775192826642470) (lf 139104396091621) (lf 139104396091621)) (lf 3293509)) (node (node (lf 7181131819) (lf 1117024657037197352) (lf 7181131819) (lf 7181131819)) (node (lf 100949364644900102929465414) (lf 1044951123436044330) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587536) (lf 1153035865225297962) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3473789)) (node (node (lf 92487031319405306755432466) (lf 8855301945472603127860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1630359) (lf 936825693676109836) (lf 1630359) (lf 1630359)) (node (lf 9445854497302812360920) (lf 1062953972912341048) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 918841539252813888))) (node (node (node (lf 13624254603) (lf 9150395795362336374814) (lf 13624254603) (lf 13624254603)) (node (lf 4362575925) (lf 9298113881832055013440) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 7674611236765148987428) (lf 7047274567) (lf 7047274567)) (lf 3293455)) (node (node (lf 1302559) (lf 1144009971319816232) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 1144050653250650208) (lf 116561924366530) (lf 116561924366530)) (node (lf 69826438094895) (lf 7010609516003201613862) (lf 69826438094895) (lf 69826438094895)) (lf 3375445)) (node (node (lf 7315218445) (lf 95663954542638) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192783) (lf 846774592051052594) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306045013) (lf 114354578456624) (lf 66528306045013) (lf 66528306045013)) (lf 918841536971112478)) (node (node (lf 64324987412501) (lf 9150539922645040398388) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007699) (lf 1153024868095590412) (lf 1007699) (lf 1007699)) (node (lf 17114816755) (lf 8707746011679214305340) (lf 17114816755) (lf 17114816755)) (lf 131954482479176))) (node (node (node (lf 11745222795) (lf 7822284265248361283614) (lf 11745222795) (lf 11745222795)) (node (lf 35738356244527) (lf 954876376337989704) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500509225) (lf 801730897383931940) (lf 66527500509225) (lf 66527500509225)) (lf 3375405)) (node (node (lf 417827) (lf 136347495383080) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1004392886789505044) (lf 1663051) (lf 1663051)) (node (lf 131407143362735) (lf 846770192460939306) (lf 131407143362735) (lf 131407143362735)) (lf 3539291)) (node (node (lf 61026184060967) (lf 1116988373153153070) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 1062963868517163088) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1044949469739221040) (lf 139104664461525) (lf 139104664461525)) (lf 6442999848)) (node (node (lf 134702322573461) (lf 1144019866924613690) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 6936777490517815869454) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 9003074061943710777406) (lf 141304224653533) (lf 141304224653533)) (lf 116561319559252))) (node (node (node (lf 12013707411) (lf 8855355976573503766558) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 8855365009061525962828) (lf 8523341855) (lf 8523341855)) (node (lf 15906726091) (lf 1153024869706203172) (lf 15906726091) (lf 15906726091)) (lf 3277113)) (node (node (lf 1884327) (lf 112156629106728) (lf 1884327) (lf 1884327)) (node (lf 130305886871693) (lf 950352991003951142) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695729) (lf 1062942977796014122) (lf 62129722695729) (lf 62129722695729)) (lf 3408241)) (node (node (lf 1071961176664227982) (lf 9150666020136072118318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 974931) (lf 747674507178983436) (lf 974931) (lf 974931)) (node (lf 16712130791) (lf 1098976173398360114) (lf 16712130791) (lf 16712130791)) (lf 878307492533633076)) (node (node (lf 11437260579666500304918) (lf 1135023662652096570) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1827023) (lf 9002776801278559600660) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102) (lf 1144050657881211000)))) (node (node (node (node (lf 13020315786) (lf 8855220868584682405918) (lf 13020315786) (lf 13020315786)) (node (lf 94905178124558541550600218) (lf 7822338327135587500096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 1153055654958497812) (lf 6778560549) (lf 6778560549)) (lf 141304224751809)) (node (node (lf 14496743572) (lf 9298239963929923944478) (lf 14496743572) (lf 14496743572)) (node (lf 17181450430) (lf 1135023662652194900) (lf 17181450430) (lf 17181450430)) (node (lf 9298240007368016167116) (lf 140748628820006) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457353)) (node (node (lf 128654538793098) (lf 1144050653250650152) (lf 128654538793098) (lf 128654538793098)) (node (lf 131405532684431) (lf 5570494512) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 9003074050948594499626) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 133052988022930) (lf 927840484519903284) (lf 133052988022930) (lf 133052988022930)) (node (lf 6510288981) (lf 1098955282677366796) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315186392) (lf 1044949469739221048) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 105559559266368))) (node (node (node (lf 13624500363) (lf 86866250907678) (lf 13624500363) (lf 13624500363)) (node (lf 499765) (lf 1135012667535917120) (lf 499765) (lf 499765)) (node (lf 16577798375) (lf 1153014974101405732) (lf 16577798375) (lf 16577798375)) (lf 3490077)) (node (node (lf 105014032031887) (lf 927840484519739432) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 132507192090799) (lf 8781496947082539794470) (lf 132507192090799) (lf 132507192090799)) (lf 3490133)) (node (node (lf 4094042125) (lf 864786790799114286) (lf 4094042125) (lf 4094042125)) (node (lf 62128917192777) (lf 122608297689144) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434528969722038816768052) (lf 17180327984) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 86867861594142)) (node (node (lf 31339638464533) (lf 1135006070466150452) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 8707800028486463782924) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 9002947960054632546364) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 927853686511222860))) (node (node (node (lf 13892968591) (lf 9298023791147809767454) (lf 13892968591) (lf 13892968591)) (node (lf 4362592287) (lf 1080980466318344264) (lf 4362592287) (lf 4362592287)) (node (lf 136905372803301) (lf 1153019372147982372) (lf 136905372803301) (lf 136905372803301)) (lf 3178801)) (node (node (lf 1474725) (lf 954868679756480552) (lf 1474725) (lf 1474725)) (node (lf 15772262603) (lf 1004396186398179364) (lf 15772262603) (lf 15772262603)) (node (lf 8855513644349823500462) (lf 1062942977795948586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440993)) (node (node (lf 91277957943850287122169894) (lf 9150512897748741242926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726246480931749908) (lf 8559955859918876213260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618513108) (lf 1062977062656868400) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 139651063988264)) (node (node (lf 134702322458773) (lf 138546787188794) (lf 134702322458773) (lf 134702322458773)) (node (lf 761941) (lf 738671705970737172) (lf 761941) (lf 761941)) (node (lf 139104664527037) (lf 8707800059272789360708) (lf 139104664527037) (lf 139104664527037)) (lf 1144030866671910996))) (node (node (node (lf 5704425491) (lf 7822347315643144585246) (lf 5704425491) (lf 5704425491)) (node (lf 140200686117023) (lf 9298113888429124780108) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772246187) (lf 9003074047650059616292) (lf 15772246187) (lf 15772246187)) (lf 3473723)) (node (node (lf 57727112241189) (lf 1080977167783411752) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 1044957720237375526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488242360368) (lf 7674692304856976687146) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3252619)) (node (node (lf 35737416622121) (lf 864790088797077556) (lf 35737416622121) (lf 35737416622121)) (node (lf 974871) (lf 6567806579146423091212) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 8781496953679609561138) (lf 2039929) (lf 2039929)) (lf 1080971125033140276)) (node (node (lf 4362543157) (lf 138546787385402) (lf 4362543157) (lf 4362543157)) (node (lf 106994141370981130044981282) (lf 1062930883168043028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358985919) (lf 86865311236126)))) (node (node (node (node (lf 2617368583) (lf 810734798238023710) (lf 2617368583) (lf 2617368583)) (node (lf 4362575931) (lf 9371864829330008408128) (lf 4362575931) (lf 4362575931)) (node (lf 15638241445) (lf 7674593222366639472676) (lf 15638241445) (lf 15638241445)) (lf 1157564759124410560)) (node (node (lf 3959676955) (lf 9372080983420424912926) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 9372026969911710318676) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598604) (lf 7674647266661679644710) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391821)) (node (node (lf 4094042155) (lf 810743595270570030) (lf 4094042155) (lf 4094042155)) (node (lf 8781650092566125265038) (lf 122608163455024) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 97860293378096) (lf 16846315699) (lf 16846315699)) (lf 3506559)) (node (node (lf 31339638579237) (lf 1116991671688036404) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120967257) (lf 855760899175546892) (lf 8120967257) (lf 8120967257)) (node (lf 8389615675) (lf 140753326932024) (lf 8389615675) (lf 8389615675)) (lf 1116998268757762112))) (node (node (node (lf 13691363466) (lf 86867861520414) (lf 13691363466) (lf 13691363466)) (node (lf 139101174472885) (lf 9372026958916594040896) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040911015) (lf 855774093315014692) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 999903581552427150) (lf 1116991671687872552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5302181895) (lf 950352989259120652) (lf 5302181895) (lf 5302181895)) (node (lf 140203907735759) (lf 8560226090190170095654) (lf 140203907735759) (lf 140203907735759)) (lf 3424599)) (node (node (lf 7315365925) (lf 864786792409727022) (lf 7315365925) (lf 7315365925)) (node (lf 16174948557) (lf 1044951124644003900) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 1062952873400696880) (lf 139104664576213) (lf 139104664576213)) (lf 1135014319085289502)) (node (node (lf 64325524299813) (lf 105557948629050) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810587) (lf 8781713105571002810380) (lf 1810587) (lf 1810587)) (node (lf 14020088509751603462204) (lf 1153049060572987452) (lf 14020088509751603462204) (lf 14020088509751603462204)) (lf 1117004870861127756))) (node (node (node (lf 1171597) (lf 954849988058873886) (lf 1171597) (lf 1171597)) (node (lf 4228341807) (lf 131948912312392) (lf 4228341807) (lf 4228341807)) (node (lf 136355080093924) (lf 1044925280483213348) (lf 136355080093924) (lf 136355080093924)) (lf 3424565)) (node (node (lf 15302295717) (lf 1144019866924613672) (lf 15302295717) (lf 15302295717)) (node (lf 59928551710733) (lf 116009483042852) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 801734195918815274) (lf 1974385) (lf 1974385)) (lf 3228003)) (node (node (lf 105015105904783) (lf 8855392014166615818286) (lf 105015105904783) (lf 105015105904783)) (node (lf 9003002018649834406036) (lf 6567779557548658819084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 1071986461069115440) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 107214061240366)) (node (node (lf 1098977826827436180) (lf 954876376337989690) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 8707601874500905631764) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345131196) (lf 1153049061915164752) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 138546787385379))) (node (node (node (lf 14295408787) (lf 9298086841542593069086) (lf 14295408787) (lf 14295408787)) (node (lf 139650863194270) (lf 1135019264605683788) (lf 139650863194270) (lf 139650863194270)) (node (lf 68727060930661) (lf 765703199339659302) (lf 68727060930661) (lf 68727060930661)) (lf 3375425)) (node (node (lf 31339370061861) (lf 1080980466318344232) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854107422429315212) (lf 950357389318963242) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107217) (lf 9002857878166480322602) (lf 132507192107217) (lf 132507192107217)) (lf 3449251)) (node (node (lf 7583703081) (lf 1116991671687921716) (lf 7583703081) (lf 7583703081)) (node (lf 1777863) (lf 8707628891700623392780) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466033208) (lf 1153049059901898802) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 113262784528442)) (node (node (lf 8120705081) (lf 1144046255204073530) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 6936777493816350752788) (lf 1876163) (lf 1876163)) (lf 9445881521099734106334) (lf 927828389891735582)))) (node (node (node (node (lf 5033517067) (lf 7600869293167915466782) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860085) (lf 9150512907644345892928) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 6567806592340562624548) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 172045) (lf 927837185984806952) (lf 172045) (lf 172045)) (node (lf 46734412161093) (lf 1117024657037197408) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574767) (lf 1044926379994841126) (lf 69826572574767) (lf 69826572574767)) (lf 3539277)) (node (node (lf 2885984269) (lf 864786790262194222) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412365) (lf 129757338239024) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329415253) (lf 1098976173398310960) (lf 68727329415253) (lf 68727329415253)) (lf 878300893987373086)) (node (node (lf 33538661834773) (lf 927840485727911988) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040025) (lf 7231970430594467725324) (lf 2040025) (lf 2040025)) (node (lf 8255266875) (lf 9002866895261339729980) (lf 8255266875) (lf 8255266875)) (lf 112163272884296))) (node (node (node (lf 43433863667727) (lf 1144001175226892318) (lf 43433863667727) (lf 43433863667727)) (node (lf 16912982196) (lf 927853678659469384) (lf 16912982196) (lf 16912982196)) (node (lf 62129454227529) (lf 1062939679261065252) (lf 62129454227529) (lf 62129454227529)) (lf 3162407)) (node (node (lf 6510092319) (lf 113254932627496) (lf 6510092319) (lf 6510092319)) (node (lf 99135754527527676485877828) (lf 950362884863918092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773485231) (lf 1153051258119880742) (lf 140203773485231) (lf 140203773485231)) (lf 3359067)) (node (node (lf 1433647) (lf 9371810776238875213870) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 140750105501756) (lf 1728707) (lf 1728707)) (node (lf 139104933028021) (lf 1062953972912341040) (lf 139104933028021) (lf 139104933028021)) (lf 107215269134376)) (node (node (lf 93091568025196665124454420) (lf 105559559241786) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056347) (lf 765690005736996878) (lf 2056347) (lf 2056347)) (node (lf 139105067180221) (lf 1153052359107919932) (lf 139105067180221) (lf 139105067180221)) (lf 1080977173353726030))) (node (node (node (lf 13959807116) (lf 1134993975838048286) (lf 13959807116) (lf 13959807116)) (node (lf 69823216705583) (lf 1144050653250650184) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315742763) (lf 7674692301558441803812) (lf 7315742763) (lf 7315742763)) (lf 3408183)) (node (node (lf 88859811084653856798556166) (lf 131948912115752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827885064449117683724) (lf 1044957720103157796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 1153019372550635562) (lf 62129856913489) (lf 62129856913489)) (lf 3244399)) (node (node (lf 131404458745999) (lf 1080959575597514798) (lf 131404458745999) (lf 131404458745999)) (node (lf 729159) (lf 8560027917512914272268) (lf 729159) (lf 729159)) (node (lf 991351) (lf 846774590507515954) (lf 991351) (lf 991351)) (lf 1116999921649516590)) (node (node (lf 3825623063) (lf 1144027563506122810) (lf 3825623063) (lf 3825623063)) (node (lf 794719) (lf 6936723450620822208532) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 1153052362060709992) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1117024662070427760))) (node (node (node (lf 1237015) (lf 9150539910550412492830) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 9371900865823608832078) (lf 4362592305) (lf 4362592305)) (node (lf 8389501005) (lf 1153014974235623462) (lf 8389501005) (lf 8389501005)) (lf 3522881)) (node (node (lf 10920940896786848227364) (lf 131948912312360) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 44535523139599) (lf 1004406082405629994) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419347153) (lf 1153025969620500522) (lf 141303419347153) (lf 141303419347153)) (lf 3375485)) (node (node (lf 1466419) (lf 7527136372163099492404) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 76969572433932) (lf 1728663) (lf 1728663)) (node (lf 136905775554793) (lf 1062952873400696888) (lf 136905775554793) (lf 136905775554793)) (lf 136352529055802)) (node (node (lf 66524279119913) (lf 918839882200711232) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990891) (lf 1098959680723943444) (lf 1990891) (lf 1990891)) (lf 9408965512754617893054) (lf 1116979577059868702))))) (node (node (node (node (node (lf 1204363) (lf 7084333437505344225310) (lf 1204363) (lf 1204363)) (node (lf 94902964506261946789871642) (lf 1116998268757803072) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 8707800032884510294036) (lf 7852597349) (lf 7852597349)) (lf 141304358969537)) (node (node (lf 10671546515) (lf 1134993975838244894) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744829) (lf 9372062995410194464846) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507057823949) (lf 936839987327270950) (lf 132507057823949) (lf 132507057823949)) (lf 3375433)) (node (node (lf 129204361715851) (lf 1135039055815114792) (lf 129204361715851) (lf 129204361715851)) (node (lf 100948774286038799349235726) (lf 1062965521945559082) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153054011731837136) (lf 8707908131370195288106) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506557)) (node (node (lf 12081062034) (lf 9150449850652492824628) (lf 12081062034) (lf 12081062034)) (node (lf 2023575) (lf 1044912086343614476) (lf 2023575) (lf 2023575)) (node (lf 1153058410315284712) (lf 1071961172301299768) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 927848738507571264))) (node (node (node (lf 10403045515) (lf 9297969747952281223198) (lf 10403045515) (lf 10403045515)) (node (lf 68723839311925) (lf 9371900858127027437632) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 8560054952304818077732) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 2080563215) (lf 98959939239976) (lf 2080563215) (lf 2080563215)) (node (lf 125358017388738) (lf 1144052852273938528) (lf 125358017388738) (lf 125358017388738)) (node (lf 110621361578709332567834670) (lf 7231970444888118886438) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3391829)) (node (node (lf 4094042149) (lf 1116988373153038382) (lf 4094042149) (lf 4094042149)) (node (lf 53331750395977) (lf 936846585403932722) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 127550328602672) (lf 66528305913909) (lf 66528305913909)) (lf 927848736225869854)) (node (node (lf 33538930286629) (lf 9298113875234985246772) (lf 33538930286629) (lf 33538930286629)) (node (lf 1007691) (lf 7231979437793722482700) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 1153029269363392572) (lf 17114816747) (lf 17114816747)) (lf 136352529055816))) (node (node (node (lf 13892706443) (lf 864777996316704798) (lf 13892706443) (lf 13892706443)) (node (lf 35738356244511) (lf 113256140750920) (lf 35738356244511) (lf 35738356244511)) (node (lf 108807751488355205487820840) (lf 6936777502612443775012) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457325)) (node (node (lf 1351717) (lf 139646432919592) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 950352989795991572) (lf 5302231115) (lf 5302231115)) (node (lf 140203773255855) (lf 855777391849898026) (lf 140203773255855) (lf 140203773255855)) (lf 3318163)) (node (node (lf 61026184060943) (lf 1144009971320029230) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 1099008065611399276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 1062963868517138480) (lf 139104664461493) (lf 139104664461493)) (lf 13087014952)) (node (node (lf 103915996881045) (lf 116553870278714) (lf 103915996881045) (lf 103915996881045)) (node (lf 794717) (lf 8707709957593427836942) (lf 794717) (lf 794717)) (node (lf 141304224653501) (lf 1153051259730493502) (lf 141304224653501) (lf 141304224653501)) (lf 1080980471888609364))) (node (node (node (lf 12013756563) (lf 9150503881753393463326) (lf 12013756563) (lf 12013756563)) (node (lf 69823216607263) (lf 954875277631717452) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906726059) (lf 8707718976887310499876) (lf 15906726059) (lf 15906726059)) (lf 3359035)) (node (node (lf 15436464295) (lf 1080976068271767592) (lf 15436464295) (lf 15436464295)) (node (lf 121509793800333) (lf 122606686961702) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722499121) (lf 140748897321002) (lf 62129722499121) (lf 62129722499121)) (lf 3457393)) (node (node (lf 3288719401) (lf 9298239972726016966702) (lf 3288719401) (lf 3288719401)) (node (lf 679959) (lf 8560036924712169029644) (lf 679959) (lf 679959)) (node (lf 17114783987) (lf 140749434191922) (lf 17114783987) (lf 17114783987)) (lf 107214463893556)) (node (node (lf 11437512784544570687526) (lf 1144030862041055290) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2089183) (lf 801722100888240148) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550) (lf 1144052856904466556)))) (node (node (node (node (lf 4630618117) (lf 9150368773764572102686) (lf 4630618117) (lf 4630618117)) (node (lf 1548349) (lf 918839883542921280) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 747687701318516772) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 1269787) (lf 9372026940224896368670) (lf 1269787) (lf 1269787)) (node (lf 17181450428) (lf 1144030862041153620) (lf 17181450428) (lf 17181450428)) (node (lf 1135039063399416036) (lf 801731996895559718) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490121)) (node (node (lf 15704875146) (lf 1144052852273938472) (lf 15704875146) (lf 15704875146)) (node (lf 8781650092566125297862) (lf 14965735472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 1153051258388316202) (lf 16577896691) (lf 16577896691)) (lf 3408255)) (node (node (lf 16241811602) (lf 954862082686779444) (lf 16241811602) (lf 16241811602)) (node (lf 5973385289) (lf 140746883989516) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410180968664) (lf 1062963868517138488) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 107215269396544))) (node (node (node (lf 1155085) (lf 918821190502924318) (lf 1155085) (lf 1155085)) (node (lf 8389107765) (lf 1144019866924875840) (lf 8389107765) (lf 8389107765)) (node (lf 15638257863) (lf 801730896981262372) (lf 15638257863) (lf 15638257863)) (lf 3522845)) (node (node (lf 999886538786652302) (lf 954862082686615592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302198343) (lf 9372081032898448162936) (lf 5302198343) (lf 5302198343)) (node (lf 140203907735783) (lf 9002857875967457067046) (lf 140203907735783) (lf 140203907735783)) (lf 3539285)) (node (node (lf 7315365937) (lf 7527136368864564609070) (lf 7315365937) (lf 7315365937)) (node (lf 132505178595533) (lf 127558314950712) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104933028083) (lf 882808885621522480) (lf 139104933028083) (lf 139104933028083)) (lf 107212987695134)) (node (node (lf 64325255864357) (lf 1144013269855109172) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1153035863212032012) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 1153035866433257532) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 954875284275494988))) (node (node (node (lf 96217938911371) (lf 9371810767442782191646) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523358271) (lf 1117009263874179144) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664621465828) (lf 846766893926121508) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277107)) (node (node (lf 15302295717) (lf 105559559241768) (lf 15302295717) (lf 15302295717)) (node (lf 15772278987) (lf 116009482977316) (lf 15772278987) (lf 15772278987)) (node (lf 9372026984762365821102) (lf 1071950177184907306) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3473761)) (node (node (lf 91277957943850287122137102) (lf 9298086850338686091310) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 9002677717688710758412) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 1071984262045827120) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878300895061114926)) (node (node (lf 846776247694688404) (lf 139646433034298) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369933) (lf 6567779561946705330196) (lf 8389369933) (lf 8389369933)) (node (lf 139104664395965) (lf 1153049061109858372) (lf 139104664395965) (lf 139104664395965)) (lf 131948912312355))) (node (node (node (lf 5704425477) (lf 927828391100006430) (lf 5704425477) (lf 5704425477)) (node (lf 140200551768223) (lf 9371900864724097204300) (lf 140200551768223) (lf 140200551768223)) (node (lf 9224444023324234301610) (lf 1153051257985663012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506491)) (node (node (lf 31339370061863) (lf 1117005965339246632) (lf 31339370061863) (lf 31339370061863)) (node (lf 8117504253868195217548) (lf 140751649685542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 8560136020396645777450) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375481)) (node (node (lf 62125695688745) (lf 98960878813236) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038938879508502) (lf 765688906225369100) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306077753) (lf 9002857882564526833714) (lf 66528306077753) (lf 66528306077753)) (lf 1144021519816441908)) (node (node (lf 3825639465) (lf 139646433230906) (lf 3825639465) (lf 3825639465)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581)) (lf 141304358887615) (lf 864777994169024542)))) (node (node (node (node (lf 4764852231) (lf 7084360459103108497438) (lf 4764852231) (lf 4764852231)) (node (lf 68723839311931) (lf 7822347334334842257472) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 8560036937906308562980) (lf 16443613413) (lf 16443613413)) (lf 1157564759124345024)) (node (node (lf 10671579283) (lf 95661404307496) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 9298276022413756923988) (lf 1630403) (lf 1630403)) (node (lf 1135039063399366860) (lf 846767993437749286) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3440973)) (node (node (lf 3288686605) (lf 7600869301964008489006) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092016033906830) (lf 122608297689136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 846774590507466800) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539327)) (node (node (lf 31339638579221) (lf 1135006070465953844) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 1062926485121597452) (lf 8120901705) (lf 8120901705)) (node (lf 8523833451) (lf 140753863868472) (lf 8523833451) (lf 8523833451)) (lf 1116999922857476160))) (node (node (node (lf 1171471) (lf 1080950779504181278) (lf 1171471) (lf 1171471)) (node (lf 12886450356) (lf 9298276011418640646208) (lf 12886450356) (lf 12886450356)) (node (lf 16577781927) (lf 882795691481890852) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 1144013269854748712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 116007872364556) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735727) (lf 1153035864956862502) (lf 140203907735727) (lf 140203907735727)) (lf 3473751)) (node (node (lf 7315169293) (lf 8855301942174068244526) (lf 7315169293) (lf 7315169293)) (node (lf 131955422773452) (lf 1062965523153518652) (lf 131955422773452) (lf 131955422773452)) (node (lf 139104664576181) (lf 1098981670956531760) (lf 139104664576181) (lf 139104664576181)) (lf 1144021518340046878)) (node (node (lf 64325524299797) (lf 918839882200645690) (lf 64325524299797) (lf 64325524299797)) (node (lf 2056403) (lf 1153055654421626892) (lf 2056403) (lf 2056403)) (node (lf 141304224768237) (lf 8781713131959281877052) (lf 141304224768237) (lf 141304224768237)) (lf 1144026468625399884))) (node (node (node (lf 14026924173) (lf 86867861635102) (lf 14026924173) (lf 14026924173)) (node (lf 4228341791) (lf 138546787385416) (lf 4228341791) (lf 4228341791)) (node (lf 136355549880550) (lf 1062939679261130788) (lf 136355549880550) (lf 136355549880550)) (lf 3506485)) (node (node (lf 1368103) (lf 113254932742184) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 122606552809508) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 6936777505910978658346) (lf 62129856946281) (lf 62129856946281)) (lf 3260771)) (node (node (lf 131404458746027) (lf 9150539919346505515054) (lf 131404458746027) (lf 131404458746027)) (node (lf 9002984002601856041108) (lf 738667308461096972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040562678857908) (lf 1099008059235991600) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 927848737299611694)) (node (node (lf 9002857884217955877012) (lf 113256140750906) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353237) (lf 9002749779680795328532) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345000124) (lf 8781713142954398154832) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 138546787385411))) (node (node (node (lf 117110136283283) (lf 9371873817837565493278) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287591070) (lf 1144026463994642508) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 68727060930637) (lf 6936741474914936373286) (lf 68727060930637) (lf 68727060930637)) (lf 3408193)) (node (node (lf 57727649128485) (lf 1117009263874179112) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 116009885696042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 1153024870108856362) (lf 132507192074449) (lf 132507192074449)) (lf 3473785)) (node (node (lf 7583834161) (lf 1135006070465839156) (lf 7583834161) (lf 7583834161)) (node (lf 2023641) (lf 9002776796880513089548) (lf 2023641) (lf 2023641)) (node (lf 113643491687329514818043960) (lf 9003074055346641010738) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 116561319460922)) (node (node (lf 8120639529) (lf 1135043453861691450) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 9002812830075578630164) (lf 1925351) (lf 1925351)) (lf 9445881521099733975230) (lf 954849988058611742)))) (node (node (node (node (lf 9597722763) (lf 7822230222052832739358) (lf 9597722763) (lf 9597722763)) (node (lf 499771) (lf 954868680561950784) (lf 499771) (lf 499771)) (node (lf 16443547813) (lf 765702100364902436) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 499733) (lf 95663954444328) (lf 499733) (lf 499733)) (node (lf 97926681079912863791333380) (lf 1135039055815114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856700463) (lf 1062940778772758566) (lf 62129856700463) (lf 62129856700463)) (lf 3359055)) (node (node (lf 7315218469) (lf 95662343929902) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434573) (lf 130849266360368) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867109) (lf 140749434142768) (lf 68727597867109) (lf 68727597867109)) (lf 107212987383838)) (node (node (lf 64325524299827) (lf 9150512901047276126260) (lf 64325524299827) (lf 64325524299827)) (node (lf 761931) (lf 7674692288364302270476) (lf 761931) (lf 761931)) (node (lf 17114833147) (lf 1153025970828460092) (lf 17114833147) (lf 17114833147)) (lf 113262784528456))) (node (node (node (lf 9961448981879698046982) (lf 864777994706092062) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 138551351550132) (lf 954875276826345544) (lf 138551351550132) (lf 138551351550132)) (node (lf 66528037642313) (lf 1071946878650023972) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)) (node (node (lf 794689) (lf 116553870164008) (lf 794689) (lf 794689)) (node (lf 12101460473106039095364) (lf 1004406080392364044) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411798191) (lf 1153052357631524902) (lf 131407411798191) (lf 131407411798191)) (lf 3391835)) (node (node (lf 26941189349391) (lf 927837185985019950) (lf 26941189349391) (lf 26941189349391)) (node (lf 1990867) (lf 140751649865788) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 1071961172301299760) (lf 136905641205973) (lf 136905641205973)) (lf 13086818344)) (node (node (lf 93091568025198314593222676) (lf 1080969471201902650) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956932425629850) (lf 8560054940210190172174) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 1153055657642852412) (lf 141304224719085) (lf 141304224719085)) (lf 1117005970372755534))) (node (node (node (lf 3422724115) (lf 1144001175227007006) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705567) (lf 1144052852273938504) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181262891) (lf 8560136017098110894116) (lf 7181262891) (lf 7181262891)) (lf 3424567)) (node (node (lf 1425575) (lf 136347495497768) (lf 1425575) (lf 1425575)) (node (lf 100344827939109294114947084) (lf 1062965521542905892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 846770192461004842) (lf 62129856913457) (lf 62129856913457)) (lf 3285391)) (node (node (lf 855780147877691534) (lf 1116988373153349678) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 974937) (lf 8707601870102859120652) (lf 974937) (lf 974937)) (node (lf 1040503) (lf 936846584397103154) (lf 1040503) (lf 1040503)) (lf 1135014320159031342)) (node (node (lf 7986421811) (lf 116554675683386) (lf 7986421811) (lf 7986421811)) (node (lf 778319) (lf 765693303735009300) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 1153055660595642472) (lf 2089087) (lf 2089087)) (lf 1135039060579942512))) (node (node (node (lf 253975) (lf 9298113863140357341214) (lf 253975) (lf 253975)) (node (lf 4362575929) (lf 1117005965339394126) (lf 4362575929) (lf 4362575929)) (node (lf 139104396091627) (lf 801731996492890150) (lf 139104396091627) (lf 139104396091627)) (lf 3547567)) (node (node (lf 1400875) (lf 136347495694376) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 950367284923760682) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419314385) (lf 1153029268155433002) (lf 141303419314385) (lf 141303419314385)) (lf 3391869)) (node (node (lf 3959857203) (lf 7600923348458071916596) (lf 3959857203) (lf 3959857203)) (node (lf 2023647) (lf 846753699786522636) (lf 2023647) (lf 2023647)) (node (lf 141303956300009) (lf 1098981670956531768) (lf 141303956300009) (lf 141303956300009)) (lf 138551552344122)) (node (node (lf 66524816023593) (lf 927847081589669952) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925315) (lf 140747420925972) (lf 1925315) (lf 1925315)) (lf 141304359002361) (lf 1134993975837786142))))) (node (node (node (node (node (lf 1597579) (lf 7822203200455068467230) (lf 1597579) (lf 1597579)) (node (lf 94905178124558541550665770) (lf 1135012667535720512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258181) (lf 1153049057888632852) (lf 7047258181) (lf 7047258181)) (lf 141304358904001)) (node (node (lf 1237141) (lf 1144001175227203614) (lf 1237141) (lf 1237141)) (node (lf 12953567420) (lf 1080980466318442580) (lf 12953567420) (lf 12953567420)) (node (lf 139104396091597) (lf 1044926379994775590) (lf 139104396091597) (lf 139104396091597)) (lf 3408201)) (node (node (lf 11678343306) (lf 1144046255204073512) (lf 11678343306) (lf 11678343306)) (node (lf 100949364644900102929465358) (lf 1098994318964588586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804368) (lf 8781695107665167712298) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539325)) (node (node (lf 16241819827) (lf 9298023803242437673012) (lf 16241819827) (lf 16241819827)) (node (lf 9076798002143725928598) (lf 1062926485121531916) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153058410315284696) (lf 936856480001851448) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 954870336271843392))) (node (node (node (lf 11476787339) (lf 9371756724247253647390) (lf 11476787339) (lf 11476787339)) (node (lf 532541) (lf 1080969471202164800) (lf 532541) (lf 532541)) (node (lf 7449927719) (lf 8707628904894762926116) (lf 7449927719) (lf 7449927719)) (lf 3440925)) (node (node (lf 4228112399) (lf 864790088797028392) (lf 4228112399) (lf 4228112399)) (node (lf 125358554259650) (lf 9298276037806919712880) (lf 125358554259650) (lf 125358554259650)) (node (lf 110620845065368920025317422) (lf 8560136018197622521894) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424597)) (node (node (lf 3288637453) (lf 1135002771930955822) (lf 3288637453) (lf 3288637453)) (node (lf 62127843418185) (lf 1062972119552196658) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329300565) (lf 129749620293680) (lf 68727329300565) (lf 68727329300565)) (lf 954870333990141982)) (node (node (lf 33538930286613) (lf 1080962874132398132) (lf 33538930286613) (lf 33538930286613)) (node (lf 1007643) (lf 8707718963693170966540) (lf 1007643) (lf 1007643)) (node (lf 1144052860663513322) (lf 8560226102284798001212) (lf 1144052860663513322) (lf 1144052860663513322)) (lf 138551552344136))) (node (node (node (lf 11745353871) (lf 8855301933377975222302) (lf 11745353871) (lf 11745353871)) (node (lf 69823350956091) (lf 1080977167783411784) (lf 69823350956091) (lf 69823350956091)) (node (lf 108807456308923179341512744) (lf 8707664933691781955620) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506477)) (node (node (lf 3557105701) (lf 105557948629032) (lf 3557105701) (lf 3557105701)) (node (lf 99740291179273090748661770) (lf 1004393987374891044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762366017742) (lf 936842186350526506) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375457)) (node (node (lf 61026049810471) (lf 918829987938271278) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 639588116121894924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 1071971067906097200) (lf 139104664330421) (lf 139104664330421)) (lf 131954482479144)) (node (node (lf 134702859460773) (lf 6443040826) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820749) (lf 1153052356020912142) (lf 6241820749) (lf 6241820749)) (node (lf 141304224522429) (lf 1153052359242137662) (lf 141304224522429) (lf 141304224522429)) (lf 1117009268907638868))) (node (node (node (lf 7748434236364146507923) (lf 9298077834343338311710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691307167) (lf 8855392030659290234956) (lf 106115691307167) (lf 106115691307167)) (node (lf 16040943787) (lf 8707800041680603316260) (lf 16040943787) (lf 16040943787)) (lf 3391803)) (node (node (lf 26940786663461) (lf 954876376337989672) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 122606687027238) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 7010609518202224869418) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)) (node (node (lf 4362477615) (lf 9372062977818008420398) (lf 4362477615) (lf 4362477615)) (node (lf 974919) (lf 8707610877302113878028) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 7010609522600271380530) (lf 17114783975) (lf 17114783975)) (lf 927848737702264884)) (node (node (lf 11437512784544570687510) (lf 131948912312378) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1826975) (lf 81367618945044) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718) (lf 783713199668396062)))) (node (node (node (node (lf 4630683653) (lf 9297942726354516951070) (lf 4630683653) (lf 4630683653)) (node (lf 35738222026805) (lf 8855355995265201438784) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 747687701855387684) (lf 16443580645) (lf 16443580645)) (lf 141303956250817)) (node (node (lf 253979) (lf 9298275992726942973982) (lf 253979) (lf 253979)) (node (lf 565315) (lf 9150666041026793046100) (lf 565315) (lf 565315)) (node (lf 1080994218402152652) (lf 6936777503711955402790) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3244363)) (node (node (lf 128654538793098) (lf 810743594331045934) (lf 128654538793098) (lf 128654538793098)) (node (lf 8191291231262545068174) (lf 103359663538224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 1153052357899960362) (lf 16443662515) (lf 16443662515)) (lf 3441023)) (node (node (lf 1482805) (lf 98962489540660) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 8707664920497642422284) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 1062977062656868408) (lf 2056315) (lf 2056315)) (lf 1080971125838446656))) (node (node (node (lf 630797) (lf 927828389891883038) (lf 630797) (lf 630797)) (node (lf 8389107765) (lf 9150666030031676768320) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 90163711967268) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 999903581552459926) (lf 98962489376808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912811079) (lf 950349690724188172) (lf 6912811079) (lf 6912811079)) (node (lf 132507192058063) (lf 1153024869840420902) (lf 132507192058063) (lf 132507192058063)) (lf 3359063)) (node (node (lf 7315267597) (lf 7600923345159537033262) (lf 7315267597) (lf 7315267597)) (node (lf 14027448525) (lf 129757338239032) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320661) (lf 936852081955274800) (lf 136905641320661) (lf 136905641320661)) (lf 1080971123556745246)) (node (node (lf 64325255864341) (lf 9150666023434607001652) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 8707908114877520871436) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 8707908141265799938108) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 112163273048140))) (node (node (node (lf 113811198828687) (lf 918821190503039006) (lf 113811198828687) (lf 113811198828687)) (node (lf 69823350956079) (lf 1135023662652096584) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117024664621465828) (lf 855774093315080228) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375413)) (node (node (lf 1867941) (lf 1080969471201902632) (lf 1867941) (lf 1867941)) (node (lf 13893197963) (lf 122606552743972) (lf 13893197963) (lf 13893197963)) (node (lf 9372026984762097385646) (lf 1098971775351783466) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490145)) (node (node (lf 105015105904807) (lf 9371873826633658515502) (lf 105015105904807) (lf 105015105904807)) (node (lf 9003002018649834406084) (lf 6272631652368769122316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 1099005860212703280) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 107214061125678)) (node (node (lf 1098981675319574692) (lf 954875276826345530) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761933) (lf 738671706507608084) (lf 761933) (lf 761933)) (node (lf 139104127525053) (lf 8707908152260916215888) (lf 139104127525053) (lf 139104127525053)) (lf 131954482479200))) (node (node (node (lf 5704687637) (lf 8855364983772758523934) (lf 5704687637) (lf 5704687637)) (node (lf 105565935485086) (lf 1080976068271931468) (lf 105565935485086) (lf 105565935485086)) (node (lf 1941613) (lf 1153052357497307172) (lf 1941613) (lf 1941613)) (lf 3522875)) (node (node (lf 57727649128487) (lf 1135020364117164072) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 116009885630506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107241) (lf 8707709972986590625834) (lf 132507192107241) (lf 132507192107241)) (lf 3408249)) (node (node (lf 62126769446959) (lf 927840484519788596) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777875) (lf 6936741460621285212172) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 1153024870645727282) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 107215269134394)) (node (node (lf 8120639541) (lf 1117024657037197370) (lf 8120639541) (lf 8120639541)) (node (lf 1925349) (lf 140747420860436) (lf 1925349) (lf 1925349)) (lf 140204578824383) (lf 86866250760222)))) (node (node (node (node (lf 1006739467) (lf 810734799177547806) (lf 1006739467) (lf 1006739467)) (node (lf 4094124085) (lf 927847082797678656) (lf 4094124085) (lf 4094124085)) (node (lf 15906676933) (lf 1153012775078117412) (lf 15906676933) (lf 15906676933)) (lf 1157564758855909568)) (node (node (lf 10671579275) (lf 864786790262095912) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 9372062998708729348180) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 855775192826708006) (lf 1957999) (lf 1957999)) (lf 3457357)) (node (node (lf 7315267627) (lf 810743596881182766) (lf 7315267627) (lf 7315267627)) (node (lf 1712209) (lf 127558314950704) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 855781789896425520) (lf 2007157) (lf 2007157)) (lf 107212987236382)) (node (node (lf 64325255864371) (lf 7822338320538517733428) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885013) (lf 1098955282677432332) (lf 16711885013) (lf 16711885013)) (node (lf 8523833403) (lf 8560145037491505184828) (lf 8523833403) (lf 8523833403)) (lf 1135014321366990912))) (node (node (node (lf 43433863536651) (lf 1116979577060016158) (lf 43433863536651) (lf 43433863536651)) (node (lf 138551351550132) (lf 9372062987713613070400) (lf 138551351550132) (lf 138551351550132)) (node (lf 15503777959) (lf 936838887815643172) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 532511) (lf 105557411708968) (lf 532511) (lf 532511)) (node (lf 126457663250626) (lf 122604942131212) (lf 126457663250626) (lf 126457663250626)) (node (lf 132507191861423) (lf 8707908129171172032550) (lf 132507191861423) (lf 132507191861423)) (lf 3490135)) (node (node (lf 7315365901) (lf 9150449847353957941294) (lf 7315365901) (lf 7315365901)) (node (lf 696403) (lf 1062972120223285308) (lf 696403) (lf 696403)) (node (lf 139104933028069) (lf 140750105313328) (lf 139104933028069) (lf 139104933028069)) (lf 107214463729704)) (node (node (lf 64324987297813) (lf 927847081589604410) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 738668407435853838) (lf 2056395) (lf 2056395)) (node (lf 141304224768189) (lf 9003074060844199149628) (lf 141304224768189) (lf 141304224768189)) (lf 954876383787122766))) (node (node (node (lf 1712271) (lf 1080950779504295966) (lf 1712271) (lf 1712271)) (node (lf 8523341883) (lf 139646433230920) (lf 8523341883) (lf 8523341883)) (node (lf 136355549880548) (lf 1098968476816965668) (lf 136355549880548) (lf 136355549880548)) (lf 3522869)) (node (node (lf 3154452519) (lf 116553870278696) (lf 3154452519) (lf 3154452519)) (node (lf 100344827939109294114947140) (lf 950362886474530852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 7674647268860702900266) (lf 62129856946257) (lf 62129856946257)) (lf 3309923)) (node (node (lf 131403384971407) (lf 9298113871936450363438) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 6936714439023520940044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 140753326932016) (lf 2023543) (lf 2023543)) (lf 107214061436974)) (node (node (lf 1098981675319459988) (lf 1117005965339246650) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353229) (lf 1153011674492731412) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 1153052360450097232) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 138551552344160))) (node (node (node (lf 14295670933) (lf 954849988864278558) (lf 14295670933) (lf 14295670933)) (node (lf 139650795946142) (lf 954876377143345230) (lf 139650795946142) (lf 139650795946142)) (node (lf 8389533805) (lf 7010528451209908797478) (lf 8389533805) (lf 8389533805)) (lf 3440961)) (node (node (lf 57728185999397) (lf 1135023662652096552) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 846770194004541482) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 8560145027595900534826) (lf 141303419347177) (lf 141303419347177)) (lf 3506553)) (node (node (lf 62126769446953) (lf 1144013269854797876) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777815) (lf 1153014972490792972) (lf 1777815) (lf 1777815)) (node (lf 13872496543862660726840) (lf 1153051258925187122) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 13087014970)) (node (node (lf 35737953542185) (lf 1144050653250650170) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990887) (lf 1153019371074240532) (lf 1990887) (lf 1990887)) (lf 9445881521099197104318) (lf 86867861372958)))) (node (node (node (node (lf 10403029131) (lf 810734800788160542) (lf 10403029131) (lf 10403029131)) (node (lf 8389107771) (lf 8855392024062220468288) (lf 8389107771) (lf 8389107771)) (node (lf 15369543845) (lf 6936741473815424745508) (lf 15369543845) (lf 15369543845)) (lf 3293443)) (node (node (lf 499725) (lf 1080959575597105192) (lf 499725) (lf 499725)) (node (lf 97926681115941660810297348) (lf 1144046255204073568) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030076637231) (lf 1098969576328593446) (lf 61030076637231) (lf 61030076637231)) (lf 3440975)) (node (node (lf 4093992973) (lf 927837185984905262) (lf 4093992973) (lf 4093992973)) (node (lf 53331750412361) (lf 134154579509296) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867093) (lf 103358120001584) (lf 68727597867093) (lf 68727597867093)) (lf 878307491057238046)) (node (node (lf 29140480991253) (lf 9298086853637220974644) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 8560136003903971360780) (lf 1007709) (lf 1007709)) (node (lf 16980599027) (lf 7674728343549600366652) (lf 16980599027) (lf 16980599027)) (lf 116561319460936))) (node (node (node (lf 9961593105863866925062) (lf 7527136360068471586846) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564735) (lf 112156629106760) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 1098968476816900132) (lf 66528037642281) (lf 66528037642281)) (lf 3326247)) (node (node (lf 303139) (lf 6442926120) (lf 303139) (lf 303139)) (node (lf 12101532535098593321030) (lf 950362884998135822) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 140203773452495) (lf 801734195516145706) (lf 140203773452495) (lf 140203773452495)) (lf 3440987)) (node (node (lf 61026184060971) (lf 954858784151896110) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728659) (lf 1044957721847988286) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 1098982770468175920) (lf 136905641205941) (lf 136905641205941)) (lf 116561319460904)) (node (node (lf 103915996995749) (lf 1116998268757737530) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510321749) (lf 1153014972625010702) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 8707746012778725933118) (lf 141304224719069) (lf 141304224719069)) (lf 1135020368882270286))) (node (node (node (lf 3422740499) (lf 7822338308443889827870) (lf 3422740499) (lf 3422740499)) (node (lf 4228243487) (lf 7822347340931912024140) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 8707709969688055742500) (lf 16040960235) (lf 16040960235)) (lf 3473719)) (node (node (lf 15436464295) (lf 138546787188776) (lf 15436464295) (lf 15436464295)) (node (lf 100344827939107644646129676) (lf 1062972118612672548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856716849) (lf 855777391849963562) (lf 62129856716849) (lf 62129856716849)) (lf 3342703)) (node (node (lf 1071952929991475342) (lf 1135002771931267118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 729111) (lf 9002749775282748817420) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 1062947375842525234) (lf 16712130803) (lf 16712130803)) (lf 1144021519413788718)) (node (node (lf 3825524759) (lf 1080980466318344250) (lf 3825524759) (lf 3825524759)) (node (lf 1040479) (lf 765693304271880212) (lf 1040479) (lf 1040479)) (lf 14093884496544902529118) (lf 1144046259834699888))) (node (node (node (lf 188423) (lf 9371900839435329765406) (lf 188423) (lf 188423)) (node (lf 4362575921) (lf 1135020364117311566) (lf 4362575921) (lf 4362575921)) (node (lf 132507057873101) (lf 91263223595046) (lf 132507057873101) (lf 132507057873101)) (lf 3227973)) (node (node (lf 3959808043) (lf 138546787385384) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 936842186552115242) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014928) (lf 8560226092389193351210) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3416479)) (node (node (lf 7717953587) (lf 7822284277342989189172) (lf 7717953587) (lf 7717953587)) (node (lf 1826967) (lf 855760899175481356) (lf 1826967) (lf 1826967)) (node (lf 141303956283625) (lf 140750105313336) (lf 141303956283625) (lf 141303956283625)) (lf 139651063988282)) (node (node (lf 11511308769138242388008) (lf 954868679756546112) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1990851) (lf 8560136008302017871892) (lf 1990851) (lf 1990851)) (lf 141304359002353) (lf 1144001175226744862))))) (node (node (node (node (node (lf 1597587) (lf 783713203023888414) (lf 1597587) (lf 1597587)) (node (lf 94905178124558541550665754) (lf 7600977398250670227520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 9003074038853966594068) (lf 7315693637) (lf 7315693637)) (lf 141304224751857)) (node (node (lf 1777813) (lf 9150666011339979096094) (lf 1777813) (lf 1777813)) (node (lf 140750441922748) (lf 1117009263874277460) (lf 140750441922748) (lf 140750441922748)) (node (lf 139104127590605) (lf 1062940778772693030) (lf 139104127590605) (lf 139104127590605)) (lf 3424585)) (node (node (lf 15704899755) (lf 1135043453861691432) (lf 15704899755) (lf 15704899755)) (node (lf 100949364644900102929432590) (lf 122607492284464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011597586640) (lf 1153049059365027882) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3359103)) (node (node (lf 133052988022930) (lf 9371810779537410097204) (lf 133052988022930) (lf 133052988022930)) (node (lf 1777753) (lf 1071933684510490636) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 140750642249784) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 105559559241763))) (node (node (node (lf 11476885643) (lf 864777994169171998) (lf 11476885643) (lf 11476885643)) (node (lf 8389140541) (lf 1116998268757999680) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 9002776810074652622884) (lf 16040927463) (lf 16040927463)) (lf 3473693)) (node (node (lf 86441664369572064459407374) (lf 98960878764072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276964839618) (lf 9372063014101892137072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203907735787) (lf 8707709970787567370278) (lf 140203907735787) (lf 140203907735787)) (lf 3473749)) (node (node (lf 7315267621) (lf 1144009971319914542) (lf 7315267621) (lf 7315267621)) (node (lf 62128917192781) (lf 116011227922488) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329169461) (lf 134148203675696) (lf 68727329169461) (lf 68727329169461)) (lf 86867861331998)) (node (node (lf 64325524332597) (lf 1116991671688233012) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608356753915930) (lf 8707745985290935238668) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 8707800054874742849596) (lf 2072701) (lf 2072701)) (lf 139651063988296))) (node (node (node (lf 13892837519) (lf 9150449838557864919070) (lf 13892837519) (lf 13892837519)) (node (lf 4362592303) (lf 116554675683400) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803303) (lf 9002812838871671652388) (lf 136905372803303) (lf 136905372803303)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 927847081589604392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 950352990869733412) (lf 13893214411) (lf 13893214411)) (node (lf 9372026984762366017710) (lf 1044928579018031146) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408225)) (node (node (lf 61026049777679) (lf 927837187193028654) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 6051198665889813790732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 140751447654448) (lf 134705544077493) (lf 134705544077493)) (lf 136352529055784)) (node (node (lf 134702859460757) (lf 136347495497786) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369941) (lf 6272631656766815633428) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 8560226106682844512324) (lf 139104664527069) (lf 139104664527069)) (lf 1135023667417153620))) (node (node (node (lf 1220629) (lf 9371864810638310735902) (lf 1220629) (lf 1220629)) (node (lf 140200686117039) (lf 9150539935839179931724) (lf 140200686117039) (lf 140200686117039)) (node (lf 16846250155) (lf 1153049058962374692) (lf 16846250155) (lf 16846250155)) (lf 3440955)) (node (node (lf 31338833174565) (lf 113256140750888) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629901) (lf 950362886608748582) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992464) (lf 7231970447087142141994) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3277173)) (node (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 581655) (lf 765688905688498188) (lf 581655) (lf 581655)) (node (lf 1144050661371822310) (lf 8707709977384637136946) (lf 1144050661371822310) (lf 1144050661371822310)) (lf 107214464090164)) (node (node (lf 11437512784544570589206) (lf 136347495694394) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 12986944728738600517712) (lf 846758097833033748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358985967) (lf 810734797835272222)))) (node (node (node (node (lf 4630814725) (lf 9371729702649489375262) (lf 4630814725) (lf 4630814725)) (node (lf 4362575931) (lf 9150503900445091135552) (lf 4362575931) (lf 4362575931)) (node (lf 15638241477) (lf 6936723459416915230756) (lf 15638241477) (lf 15638241477)) (lf 1157564759124410608)) (node (node (lf 483355) (lf 9372062969021915398174) (lf 483355) (lf 483355)) (node (lf 614467) (lf 9298239993616737894484) (lf 614467) (lf 614467)) (node (lf 1135039063399416012) (lf 7010564480006927826982) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3375437)) (node (node (lf 3288686629) (lf 7084360467899201519662) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125297806) (lf 116011093688368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 1153055656434892842) (lf 16577880243) (lf 16577880243)) (lf 3473791)) (node (node (lf 33538930286643) (lf 1080962874132201524) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510288969) (lf 846753699786588172) (lf 6510288969) (lf 6510288969)) (node (lf 8523849851) (lf 140753058463800) (lf 8523849851) (lf 8523849851)) (lf 1116998268757737507))) (node (node (node (lf 13758472331) (lf 954849988058759198) (lf 13758472331) (lf 13758472331)) (node (lf 1024061) (lf 9298239982621621616704) (lf 1024061) (lf 1024061)) (node (lf 16040911047) (lf 846766893926055972) (lf 16040911047) (lf 16040911047)) (lf 3440927)) (node (node (lf 999903581552459918) (lf 1080962874132037672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4899528711) (lf 1004392886252634124) (lf 4899528711) (lf 4899528711)) (node (lf 132507192058031) (lf 8560145025396877279270) (lf 132507192058031) (lf 132507192058031)) (lf 3408215)) (node (node (lf 4093943821) (lf 7822284274044454305838) (lf 4093943821) (lf 4093943821)) (node (lf 16174948559) (lf 855787288863948860) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320629) (lf 1044938474622779440) (lf 136905641320629) (lf 136905641320629)) (lf 1116999920575774750)) (node (node (lf 33538661720085) (lf 9372062981116543303732) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056413) (lf 1153049057351761932) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 8781695117560772362300) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1080976073842098252))) (node (node (node (lf 927837191354310794) (lf 927828389891997726) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 69823350956063) (lf 1144030862041055304) (lf 69823350956063) (lf 69823350956063)) (node (lf 131957033582820) (lf 936838887815708708) (lf 131957033582820) (lf 131957033582820)) (lf 3391797)) (node (node (lf 15302295717) (lf 1116998268757737512) (lf 15302295717) (lf 15302295717)) (node (lf 1679437) (lf 950357388916310052) (lf 1679437) (lf 1679437)) (node (lf 9372022478413690945710) (lf 140748897255466) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3514795)) (node (node (lf 131403384971431) (lf 954858784957300782) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117540287063797563540) (lf 738667307924226060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9150688575524852891828) (lf 140753058463792) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 878307492130979886)) (node (node (lf 1098981675319574676) (lf 112156629106746) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1024093) (lf 6936714443421567451156) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131228) (lf 8781695128555888640080) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 136352529055840))) (node (node (node (lf 12147925139) (lf 9150512888952648220702) (lf 12147925139) (lf 12147925139)) (node (lf 139650863194286) (lf 1117004865827766348) (lf 139650863194286) (lf 139650863194286)) (node (lf 68727060930667) (lf 1153055656032239652) (lf 68727060930667) (lf 68727060930667)) (lf 3350935)) (node (node (lf 57728185999399) (lf 116554675683368) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 122606955397162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419363565) (lf 8781496949281563050026) (lf 141303419363565) (lf 141303419363565)) (lf 3424633)) (node (node (lf 4362477609) (lf 98962489425972) (lf 4362477609) (lf 4362477609)) (node (lf 1827033) (lf 7010528436916257636364) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466164280) (lf 8707718984583891894322) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13086818362)) (node (node (lf 4362543145) (lf 1135039055815114810) (lf 4362543145) (lf 4362543145)) (node (lf 1990885) (lf 801722101290909716) (lf 1990885) (lf 1990885)) (lf 140204310388927) (lf 918821190502776862)))) (node (node (node (node (lf 5033287691) (lf 7527082316872943042590) (lf 5033287691) (lf 5033287691)) (node (lf 4094124085) (lf 8855365002464456196160) (lf 4094124085) (lf 4094124085)) (node (lf 15906676901) (lf 765702099828031524) (lf 15906676901) (lf 15906676901)) (lf 1157563659344281792)) (node (node (lf 86871821664394) (lf 95662343831592) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 936839987327336486) (lf 69826572574799) (lf 69826572574799)) (lf 3490125)) (node (node (lf 4093992997) (lf 9371756733043346669614) (lf 4093992997) (lf 4093992997)) (node (lf 44535523156041) (lf 129756532932656) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306159701) (lf 1062947375842476080) (lf 66528306159701) (lf 66528306159701)) (lf 878297595452440606)) (node (node (lf 33538661834789) (lf 918833286473154612) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777877) (lf 140746884055052) (lf 1777877) (lf 1777877)) (node (lf 8255332411) (lf 8707718990081450033212) (lf 8255332411) (lf 8255332411)) (lf 1144021520621748288))) (node (node (node (lf 43433863536647) (lf 1134993975837933598) (lf 43433863536647) (lf 43433863536647)) (node (lf 16913006781) (lf 9372081002112122585152) (lf 16913006781) (lf 16913006781)) (node (lf 1908841) (lf 1044925280483147812) (lf 1908841) (lf 1908841)) (lf 3260709)) (node (node (lf 794655) (lf 4832313384) (lf 794655) (lf 794655)) (node (lf 57729796874309) (lf 76971384438796) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485263) (lf 1153049059096592422) (lf 140203773485263) (lf 140203773485263)) (lf 3539287)) (node (node (lf 11068532865974057385996) (lf 9298023799943902789678) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1745107) (lf 1098994320172548156) (lf 1745107) (lf 1745107)) (node (lf 139104933028053) (lf 1044939574134423600) (lf 139104933028053) (lf 139104933028053)) (lf 13086703656)) (node (node (lf 93091568025198314593337364) (lf 954868679756480570) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1663131) (lf 6272640660667535507470) (lf 1663131) (lf 1663131)) (node (lf 139105067245757) (lf 1153051259596275772) (lf 139105067245757) (lf 139105067245757)) (lf 113262784675918))) (node (node (node (lf 1712269) (lf 1116979577060130846) (lf 1712269) (lf 1712269)) (node (lf 34638576082975) (lf 1135043453861691464) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925227) (lf 140748494667812) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 6912598055) (lf 6443040808) (lf 6912598055) (lf 6912598055)) (node (lf 100344237589254090412032012) (lf 1004406082002976804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946225) (lf 8707664936990316838954) (lf 62129856946225) (lf 62129856946225)) (lf 3342697)) (node (node (lf 131404458746023) (lf 9371900848231422787630) (lf 131404458746023) (lf 131404458746023)) (node (lf 729171) (lf 7010501415318493364236) (lf 729171) (lf 729171)) (node (lf 8523817079) (lf 140753863868464) (lf 8523817079) (lf 8523817079)) (lf 1080971124630487086)) (node (node (lf 3825623079) (lf 1135020364117164090) (lf 3825623079) (lf 3825623079)) (node (lf 138553297895628) (lf 747678905762365460) (lf 138553297895628) (lf 138553297895628)) (node (lf 9335178535360133824700) (lf 8781713156148537688168) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 139651063988320))) (node (node (node (lf 116560313360530) (lf 8855392005370522796062) (lf 116560313360530) (lf 116560313360530)) (node (lf 1581121) (lf 8855392031758801862734) (lf 1581121) (lf 1581121)) (node (lf 7584194637) (lf 7674611237864660615206) (lf 7584194637) (lf 7584194637)) (lf 3473729)) (node (node (lf 57728186064937) (lf 1144030862041055272) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028331806795) (lf 950362886877184042) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057856721) (lf 8707718980185845383210) (lf 132507057856721) (lf 132507057856721)) (lf 3187075)) (node (node (lf 11216124835161333678120) (lf 864790089333997620) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 2023635) (lf 801717702841729036) (lf 2023635) (lf 2023635)) (node (lf 13872496542763149099064) (lf 1044938474622779448) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 131954482479162)) (node (node (lf 66524816023605) (lf 1144052852273938490) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 846758097833099284) (lf 1892547) (lf 1892547)) (lf 9445881518900173848766) (lf 1080950779504033822)))) (node (node (node (node (lf 11476770955) (lf 8855247890182446678046) (lf 11476770955) (lf 11476770955)) (node (lf 8389107771) (lf 9150539929242110165056) (lf 8389107771) (lf 8389107771)) (node (lf 7449944167) (lf 7010528450110397169700) (lf 7449944167) (lf 7449944167)) (lf 3244303)) (node (node (lf 10478164998019837231116) (lf 1116988373152940072) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 125908377247941) (lf 1135043453861691488) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808201775) (lf 140748628885542) (lf 61029808201775) (lf 61029808201775)) (lf 3457359)) (node (node (lf 7315365931) (lf 954858784151781422) (lf 7315365931) (lf 7315365931)) (node (lf 62127843434569) (lf 17180549168) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867061) (lf 104457765847088) (lf 68727597867061) (lf 68727597867061)) (lf 107212987498526)) (node (node (lf 64324987412517) (lf 954862083492184116) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 8707709956493916209164) (lf 761883) (lf 761883)) (node (lf 16980599019) (lf 8560172059089269456956) (lf 16980599019) (lf 16980599019)) (lf 13087014984))) (node (node (node (lf 10671480971) (lf 7600923336363444011038) (lf 10671480971) (lf 10671480971)) (node (lf 4362592315) (lf 1080976068271767624) (lf 4362592315) (lf 4362592315)) (node (lf 62129453998121) (lf 140748494602276) (lf 62129453998121) (lf 62129453998121)) (lf 3457321)) (node (node (lf 319523) (lf 131948912001064) (lf 319523) (lf 319523)) (node (lf 12101532535098593321028) (lf 140747018493966) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 140203773452463) (lf 93462246850602) (lf 140203773452463) (lf 140203773452463)) (lf 3490139)) (node (node (lf 26941189316623) (lf 95663954657326) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 1062953972912513086) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 140750642249776) (lf 136905641074869) (lf 136905641074869)) (lf 6442778659)) (node (node (lf 134702859460787) (lf 1135012667535654970) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510321741) (lf 1062927584633159694) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719037) (lf 8707908142365311565886) (lf 141304224719037) (lf 141304224719037)) (lf 1144027568137027662))) (node (node (node (lf 10403094675) (lf 918821191845249054) (lf 10403094675) (lf 10403094675)) (node (lf 8523341871) (lf 927853679867445324) (lf 8523341871) (lf 8523341871)) (node (lf 16846266603) (lf 9002857874867945439268) (lf 16846266603) (lf 16846266603)) (lf 3522871)) (node (node (lf 15436464295) (lf 139646433034280) (lf 15436464295) (lf 15436464295)) (node (lf 100344827939109294114897932) (lf 1098994318561935396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 936842186350592042) (lf 62129722695761) (lf 62129722695761)) (lf 3375473)) (node (node (lf 1071961176664260750) (lf 1144009971320225838) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 680007) (lf 1153011673955860492) (lf 680007) (lf 680007)) (node (lf 17114800375) (lf 1071954575231483954) (lf 17114800375) (lf 17114800375)) (lf 107214463778868)) (node (node (lf 7986421799) (lf 1117009263874179130) (lf 7986421799) (lf 7986421799)) (node (lf 778271) (lf 8707628896098669903892) (lf 778271) (lf 778271)) (lf 14093884496544902398014) (lf 1135043458626453624))) (node (node (node (lf 1237139) (lf 1080950779504492574) (lf 1237139) (lf 1237139)) (node (lf 4362543153) (lf 1144027563506270286) (lf 4362543153) (lf 4362543153)) (node (lf 139104127639757) (lf 846767993437683750) (lf 139104127639757) (lf 139104127639757)) (lf 3260741)) (node (node (lf 3959775243) (lf 139646433230888) (lf 3959775243) (lf 3959775243)) (node (lf 61028197556239) (lf 950373881993625642) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731837160) (lf 8707800044979138199594) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3441021)) (node (node (lf 7718002739) (lf 864790090944610356) (lf 7718002739) (lf 7718002739)) (node (lf 2023623) (lf 882782497342357516) (lf 2023623) (lf 2023623)) (node (lf 141303956185305) (lf 1044939574134423608) (lf 141303956185305) (lf 141303956185305)) (lf 107215269199936)) (node (node (lf 33539064487979) (lf 105559559307328) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016514) (lf 9002857866071852417044) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 141304359002305) (lf 6641611579735509680158))))))
set_option maxRecDepth 524288 in
private def p27092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8418642b585260ad2187c3e1061d0c2e1f0830a86230f84188431387c20c4a2fcc3e30bf117c61f185f08beb0f8c2fa40b187ca02c2055c3e5015502b61f280ac8be70f8c2f945f787c617da762c59b1d8939b62b18e6c9cf716142c18ecb0aba39ea77dc16b1df502ce1f280b29e4f1aa400440af87ca02ba792ce990ae13c8e1fa844c9c5b15947164f218a8214c472b4f1f88f63a5278ec42908a13c6e1c180889ca706b40da8c4a9c8b022403880088d530f9472946a58a4e39121a2c38b066a0f3c23982991e360d1435486a50d9e1bc438186930b5a027416f4f1b879e026c04c85ad05be1c0c34bc6cf0d2d391619a83cf045a391278cced90e0538ee71d86909e2f12542734f158822113a722c5ab00da3912789c0d519593c462af8f0f8b0a16242978e2a9c7b38f415c403f807e0022784c3911e113c360f985590ae13c2e2ab858f079e08b428f8f099d6216aa783c6ed0ad93c1618e8ede9e0737dc1404f01865213a277fce250501167e2cf859d07fd3bf619682e88d0f1bc434345458a721512315c67b0c553b3e2cd826b1d9d3bee06a8c7c9df314cc2a18e569def15d437587078e120f7438385de9deb389c2ba4ef38a721612718c59507ba09542ad85de8ccb38c43324ef18b2a09547434eef8a72160a776c0811dd70f9402280ab1dd3024c6f94ee787c612c42f885f506fe09b40248e7c9dcb07cc2ac857486a30e5c1a84ee387ca12c402385f106fe39f2770c33506893b7e15582bc9cef0e5473b4edd8b1210ac1c24edb8bf63b062af85848c3b0a6415c45458c0e3b02000c0010d8618721a8c54506a13b6636786a88d371c2434d4ed787ba155c24c84e90bc6393c36f4ed58b0239b47154ecf87c63b3a73bc3371ced3b4e1ae835b03cd3b4619a838d00da148c1e483469d9f17f425985f48dc71b94371437586ea0e0c2c24ecd87aa12142e74ecb8ac2111c2c04ec98892120427f4ec7803e2de2762c3e30bf6157c2f94ec18ba23b042c24e778a6e39da1a8c33707a60d42761c08107ca02ac044803f1d7d3b06240847b1ce53afe03780089d7b03540f346478dca191a75dc33706a13ac62b886fb9d621bea75cce470ce53ade753857080e701cc0044eb5858e0eea759c53107fd3ac637e86ec9d5f164428f8ead843216aa755c39701113aa619a851d068d3a9e6f786ec9d4b182c1454e358aae38d2751c1e51d43081c74fc6591d3b1bf43324e9b866a0a641a14e498b1e392232bc7090cad12e625c8e949d33393c3754e9785561ab638486ad06d53a562b1856507fd19e633d86789d271c3c34fc6e50d3d3a462428e8f86620bba746c54507a6174a6f1c55903da378a745c23105153a261c683cf066a14742d5809b068d3a1e0bd8de886a301d41a84e8587263a0e21d85749d030e3c19483e69cff16742e94e7d865e0c4273dc44907fe11ec2cf85ce9cf310440654e7787a60d4231ac67b0c6939d61dc85d28cb71bc432d4e738ac215741ff4e259c4a1c1a738c3e304d217cc1dc80ac9cdf168c2d083fe9cdb0cec2d085129cd7102c2274e69866e0f441a84e67866e0d42732c40b09150d3619b834c8d9b1b3c3664e6387c609ac25985f69c5711247154e17884e102c70b4e61897212fc1ff4e5f8a5e14f41ff4e598c02157c1f1852b0a6a166c72c4e5d8b22084c2d54e5b82f6359272cc5f11caf129c25583fe9cab0e640444e53812a00fc055465f8cf6197a351ce310d4539463628e4f8e121c1a726c3d5090a1752725c3dd0ab6092c2ef4e4987ba156c13085de9c8f1bf437d4e458dfe38dc1a34e438d4a16ac37886fe9c8305ec0db4e3f857e38f63518e3b8dfa1a1271cc3991c5d38de37886a49c6b0f742c78e230bbe38ce37d8e318dfa1c2a717c081011138b621385f09bdb37b437d4e2b8abe0f8c22383ff0b46129c2f84e298a5614d41ff46338d9e18ca311c6fd0c45389e36686cf0de9389638486709c47163c2d54435812a02b2219c43508660e12710c43501c11b661f980de89471b642514e1f8b92104c2484e1d8832152a0e0c06103821b42340c6c30d01386e01882e185c20b9c1dd429d851a0d0414e4e19881a113a70bc4ed089d385628681849c27055c071458b816e25ba2c1c58306e6162a708c3d50ba5383e23281069c1b007c0854e0b803e1ba2325c64b02ed0a9e14882e5054d17660e180d08ba317441d785d88def0a4415346e7884e113a33fc67f0db61b9a31cc6f70c7110be20e80ce86130a4c184842f0569118622f84610775382603081828c9718e437b86488c37186c3254e07852210741514e058bd61852701c291083a0a92374c46302150bce1e882e885db0bcc1d682ec8cfb1ba433e4e01883a03326ffc4690052042a368c50d0311186620d80d08927186436883e8891f123c1f684928c5b1c243164dfd881e112a6fdc4150b9d240e48189010a3a23c26fcc02508c604326fbc6ef0de219d227dc4fb0fda215c21e88548d131b943444df5902a208421d881e89f713ec3fc843b0fed13ee21f8441110d115627d845388aa0fac2294df3812a00226f8c6c71bdf1bf435146258d4a1bc43124ded8dfa1b1a266c2c305ad132e26683f3099537ae31986cf0e2137a60478217040d379e013810a9bcb07a411f8de382f607926f0c17b041a06da6efc01d00420eea6eec061030d) (q (ReplayFast.packedGroup 6 0xfec2644f2181c6159421885f88dfb3c8437e8502a05b175437e85d2a0570e8c180502981620edc1c08312a04f104c2a55025859a002279dc25f09420aac1618f3b060d00fe809803e8dfb166c78f86fc807f00fc6f9d0131be602ba811ce950bed40860208008a03f16442d544b98be612e42fa4f3585320ef426686911e6938f61558e3d05721a143488099099940762ca8706a0370ed4174501985d20ed47665017824e307a7e2c3f90a9d3ade2ab8eb68cbf38c432f8fc4a02b38c443e50138126020c056501188f2402a807c0091dc7024c771500d812208642c88ff8a01715c437d85b08ca73b44036821702f6194a804cef10cca38c2803c2c3018d401602280ae868b0c941a24ff982f6094c7508fee980b3fe4602500384ca400602280b09f173e2c2ba4fff892a17c27fec26501613a5e1ed8e969ff712cc27f436b87b60aac1b54ff9813636c278bc46d1e2d3fde2c884730b593fd602680ae9fdf01ec7f746b58cda1ad27f9c3f909193fc60bd825304323592318c631014d1a9e1e282990d4d3fbe1298de29fdb0f047e04feb8d721c0a67cc25101fa33e27f4c3470ca7194c0db4b8997120464666415582aa04127f3c4790b593f0628f8fc09fcb147c28e899e9fbf3f7c7f38fe5198204bc5b34fe7821e04940918b6c9fcb045c08c8b7a9fbf3f7c6178b4f023a305a7efcfdf169a04a460e4fe3821e049c0918cec9fc3045c08d8d309fbf044c0888b5496e7043c0928b729fbb3f7412a826110013b5e21d8ed69fbb0974128825f10713cae1558f2a9fb7178c728ce5107cd3f662158429070905660ac830c9faf0ef41a3415982b20c2a7eacea7068d3ebe2068fae9fa7045c0918cce9fa3156c383c70707cd3f3e20b80d09d6f0ef475b4fcd85323b827e5cf191c453c962c78f250bbd3f262b88fc79c4e0f9a32fc65f0e25194e76c86529f8b09546f14e41843239027e1ce4f1c613f067588eae9f7f05ec12a855b1de23a7c0f24fbd896617da7ddc58f04b639f471985de8aa712c42a94fb9896617d2383c7070d893ede22385829f6b0f5424282e89f6714742b84fb189260b127d7c40b0ba13eb62c786a48c6318c41824fab8b2a09642ef4109803e04227d4c4b51f4f0cac1874fa5852a0eea7d1c4b106153e862138e6e9eb309647ac4f9f9cde17c27cec02502113ab63018ec08d7b164475646818d7a1a0414d4f9b898617e225ecd3f06822fb225bc4bd096e0ffa7ccc34d0b9e3e5e20a82a29f2b0ad41c246a786861a9c16f4f93878a133435383429f233a9c2b64f8f8b221ada7c6c68705793e2e35786f49f1301ec724855b0d621c327c3c2071f0b19b43824f8383da15c27c0c6a90dad37861e88e69069e145414b8de09eff0e8c16d4f1f89023c7a7bec2c30d6d3dee24283310a0d3de61cc8e7a9eef0aac3784f37877a0e2419182991e6d3dd6152841505dd39ee3038e7a8097012c0044f7388823b927b8c6010abe162236dc55f0db53dbe716844e9edb17ec2cd8f6b8abe17c27b4c55b1e5d3d9e0198304883b107437b4f658d3e1b2a7b1c3190de13d8622e848c9ebf0a5c28a834c9c7f0a641e28e3f1dc13ade75b83469ebb12542ee4e9386023a4c2ee4f5b8b1e3d462ab8f508c631a7c3184f59893217827abc58f0bb93d562c3843705793d4e1b485709ea3125c2ee4f4f874617721b5c36b0d120af27a6c70b1e97391c73e4f498b1e155c2ee4f4787ea15227a2c4c3061d3d0e2ca8f418aae177a79fc2ab060537261508dc89e7b104c245401b803600c26f8cdf106853cee74983008d4f1a543534f398cae378a773c3bd0a463b9a762c26b1d893cde7708def1e6b1b1c1f34e3d878a0a6471e8ee09c770ae471d82d49e67020c0044f318aae3cbe2c785de9e5b0edc1894f2b8d621c341834f1188320a8a787cea70685154e163830a8a9b154c1f7854c9e130ef428e8ee787ce37c41a34ee381060192000c0010d793b2620782a29cfb0f3c2c8821f0b55394e00f80309bc337842b64e4588760afa715c465021537861b282b88e13166c2f846fd9e4217c2378c2c306011bbe163830c8dcb126412f85e28dbb0a7c1a646db8c023c3a36bc3971c891b561cc8f108da70f0478446cf9dc63b9a361c6011c5519ee0f48de08bcb06cc729418187c239f206cc6071d9103060608180817f02fc06c429b851a0a6a181c3db06050d1e19a834686870cd41a14349866a0d221f3c3d907cd177e1ee85de814f0f7c05345e187ba17822eec3dd0bb90c1e1ee85e4860b0f6c183430187b60c02063c3db060902f605e80c68cdb19ec33646558cf6195235cc6cf0d711abe36786ae8c531b3c314468b8d9e1a2a34ac6e50d29190e37286428c7f1b9431f46b18de21ac2360c6f10ddd194637886508d671bf435946918dfa1a42327c6fd0c9d1ade38486b68cc71c24331466f8cde1b7235fc66f0dad188636186208cc31b6c33043e98da60fa235ec6d507d10e9e36083a68d771af41d346b98d7e0e9a35bc6b9074d1ace35d83a686d71acc1b546b58d6e0daa358c6b106d51abe35a836a8d1b1abc1b542c58d1a0b12740c3d91d013ca600181889d97020405645e387ba178a716c3e31c5910d61f28434854b0a4415245138676144a032c33d00c90d5619b8354869f0cdc1a74353866e0d4a150c29105410a8e14882a2861b) (ReplayFast.packedGroup 6 0xb12883c3e322111066118910686970ef41a5420588320812725c58f1c9544460e48618a21f16541228f40a21b125c81585e0a04b409418745f59d020ca436586e309d5158e2b285631cde395c2fa4301863a0aac1804eb18aae3ac4711510b83aa072c28685489e4f0204793510986720a4c1cc855f0709441e30485390ba133fe67f8d430222369a882c60d0515440e6bc81951b69390e1c483c70a3a390c1a34ddb8a3a376a880c23d051143fe2af8603213d43f63018d8984ce0a22658cd891a8203ac65850fb85220ff41f88397069e0d3403a854aa1f30e647564dcd9b9a350426b8dcea1ef410c5fc819117a52c4626383128cab126c24b875c86fb0df414a829321ee19542ff860b21f202dc3e687cf0f3e1f5c04683930aae01ec77282610dd618b472780a70bc600cc24a84971621195614583f11d16033c87b837d07ee114400380050142082c04b90fb016e1f3c3b387c10a4607e432a50fb85220a5419c83d3072e0d342db81e3077543e605b9067a0ce1f3287bc0b70e850df6050860905160e643048291212e001c002809706fa08c487ac07701110df614a833906fa0e0c2c285b70b960eea879c005006243c61988fb4a1df030c82e813120d943b60c890eba1d233840938cbea1d3043c08d8d248f5318ac04f47998f320c64191879a8f331ea418e87989f6b0a4414a8fb4a1cf0cbc87150e585220a541ea848505e1438e14a82931f45435e05b87329e1314e41cc8eda96230c4c3db42cd80860b3418645b18c023daa22fcd8b0912117c2f8434b87120f9a102c34b0549080e10283a5040516a62d4839d0b612be61c88f0882ab00940aa4aef956a2c647058ad795de2b5c57c812315912b5e0888ad695df2c44566811715dd2c6686b90e3024604c458c50e3959a04ac56e4ac5829a2b12153c415054d438625784a907fd437e05b8844a1bb02dc425475b8eb60ffa86ad0d5020d436e02b8500a1b3042c1fd800895af043c56b50d7966a2c440938ad6a1ab0fb406650d3803e0412868c0b511092aee585812d16592ad68688ab51576048c55750d1a1a22b340948ad6a1a304940978b10a19f1d0c00450cd805a3cd61c98f34a16f10440664b3d87e61232595c43101c12c5605b883495cb2b9458a4b13816e1c72574cb3d16252b965748ae501da2caa574c0eb01ee2ba259ecb2901ee2cf2571c841053220ea569d0b710952b165628b0b159a039c5714ac595a62b140788ae495a703ac0728ad2a19710b407050c9926202dc40150c7816e2122862c43101b92c565718b1501de2c2a861c1e3218e43148618b0aa18f078c5668ad301d6430456250c581ca03c48608ae4a187039c0f18ae3218310b406f50bf871e27f285ec0b70fd542ee1308255104d42e642380b7144d42de12989c0a16b00440a38425017d42ce05b8a2aa1631fac05b88caa15f16242c284471cbd42b635f863ca15723f4854c0b70ff5429e45e90a5816e1fa20f1c1e316562c2c0798ad2a14710f40b590a183e6348a84fc3990b112b660d281a918bd078e0f18b1501ea2b320f1c0f101ee2b620f0c1e306d207825f7d09f17de06bc620509f8332065c5e6500584ca401284ec4a10bc1384e155831d060529863d58008948b10c47094a3f948a28fc18e8a60a13706a40c98c2a94730c9c51c509986360c7c51e4a3986420ca451c4a4586320c8c5224d8b88ba1222601cc0318ca06a46c55097872a0f4c29b834c895b12b4159830aa12b103c15246a787161a9a849c40b08261602848c38f211f0c741f3402380be008c004508d871e0f041f34f598b2a3d62845ce31123942262ac84410ae53d96190849706b217741ad836507ce3d9418043598e1e1c4434f86cd06020d641f35087871e0ca4383508596f630bc0998d30a1073b242c3508188c6105c246507f887a10ec46b507d83e6035464c507b8dc61b2a83cc4150832174279ac3231e6941de457843b114d41d661f812f1715308e6118ceb18b6043c6974c23a0ea04440918c22a0eb30dc08b8cc6821311940844b5996b2316c5ce81251a5d2d6683a8b8302462d6283ac12f025230da839c3d5090e1752838c1d520df01840c5505da0de41745b6811b16a94176090905ca0df2e7c62e811919d941b6836811d025e3092836cb71022e2d6a835c0e901da30ba834c0050061419e3e7843b0f3d419620b80cca0c7418483187a1064e1e62831c32906461eba830c7cd0f3e0c7c3db505f816e20ba32ac0c50ca941760998c1ca0b7119470650599f9e360282bcd1b1a5206540c88d570c3230fa6fdc3d30a8237ec1a642019a22347c1008cbe8cab3b4403686ab0caa06ea825c0fd209531a66138c69022a30f282acb5d18d204b461e50539bfe1194828cde70775413e0b38cc29f8f3f1c2ba504d922a03f44b7504b82c6305a824c9a702f6279a32cc0911fde094c32c4c199832412468b810f1889412608a811b1855335e00180769833335c65e81271831411e2ff8288a08b0d3403b5043a086411462381ad179541160d581a917e5410e6b08bef036a3102820d04116a2043c5bb50418232044c6154b6996d232f40928c188cb3196474e8202a07f0f34016809ea07b0f4c24085410b9d40ee2fa85f70aca39ba81cc3bf07cd40de134803ea06b0efc19383e6a0670efc19183e6a0631564410502f87ee))) (q (q (ReplayFast.packedGroup 6 0x232c34486f31ee5470e20a80b5237202dc2ac807b06a2286c19a839307be232c22081f31f160aac3678a14a38310f47724e4d8b3617f47264ef98b3617f489d8ef90be11b3e2cd86cea37f377c01845638ac617ca8dec329064e27e28ddce9d04111bf62cd85fd0df946de18e8a16a2f705c48bd51b585321eb237ec3310dfa3b32337c66f0c793c0621d8f009e230d3c7888e669def155c77b51ad8bfa12cc24283310a0544ee2fe859b1d993aa602484b50301105605a84150aa702dc5144415816a10542a980b7144a15641c6851d078e27fc21d8ea88aa744ec20a838d066a02d419891b9016e15642a986eb1ee6232a2a9c07b07be393c3568e4905520aac2a98a2a9d5315b43768def1c8e11d4754809b0b51105605a8415016e286a20ac4150ad2185c05a8453016e46b4512907f1b1d105689d80b507be0cc41e791b70726105405b897f0a3e08b40f68f0b00f615647c18a2b0dd61bb472385ab07421ab415482ab0aa7154c50a4415816a44ec1e8839700ea399c28a80b7119646d420a51b9816a46de05b89fe85770aac18b82baa36b1bb47238e7d13713bd61f3843d0ab207cc77a513b816a02dc50588cb227626e275ec07b04ba3af289dc4150b220f3c3768e47227510567b989fe88271054209834ca36725dc7b988a4a363147c7c151af83e623428d6c1f3119546ae0f988b48c630c7c15580390c611bbe19686eea35301241864a77887611044664a4987e6122a520ca4106520c7453b4a4194920c8452051a380f6029a8d0c1f9234145f62318de69f9b0c8c4fe46a39e621a8c8b84f0f88ea36d2318c257093618c2115c22b2345164e10e85ac878b031462541e58e061b34740405b878a0e3419a807b0ab20f7c2208f0f1ee645f47c586eb0dda0ab432b8e4f1bde07947a08fcd0b26016a7d9c38d1f653dce1c98f72a34f024403d862d0cae198c05381e7041200cc06980fb02b93dd67ba82ea9cbb147472e454786620bb21aac547053f0a7c1aa51a5858e0cb417751a388ea16a2894c6270c561a5438291289eef0c5c7bb5171878e45c28d0c4410add467e18f84e8a33b0f1c72e519b858e463a7f2c3c11f930e447e44e1d869e387473342d5879616b41d182d4966f0d7459b457788760e4c360857706ca3a125a1c1f91685030621e843b1189016e02d80c09ebf07cc4624f539ea63f944d446f7882a1bda367c5fd0d9d3d4e0c68fe50a462a22225ce2d08951876192861c968710f42b74b378d823d4a58ecb37163a04ac5a145778d821a1c2bb8f5f05710d7e1af86b2a333043c63045718ab207c42b85121879644828cbd19712b205d444d519782d205b447c51958a3a16aa8c9c165113546462a185331cc144fe2c883cb227d1bc60b18d28849f0b0c34d86b706be1bc2121c2431372093c4f542438486096c515518f8962453a8c6cd7b035e31525f7cbef189635640ce8bf68d7b3e1c35e454b87e20ff42a5518b81c60acc2188312a31310cc070516f87d645ba8c3c3f707fa159c88e518587e20fdc2254b1187ee0a4c1fd82951621460e11e8f42a303099c7de44f189e217c28bfc6b10d7541e683c86f6a2fb155c2ca825b1ded45ee23b84eaa0e341c40e6517987da0fbc2d24029805204327f9c3ef1fe545de6ff83ba85bf048c63542d985b20e6c16f517584a609844f5517389a210f483b5171871a3aa28b7c3f30911409e8b19026a2db0fb41fc8548a2d716442c788c2a2d305c46a4516786de0eea8b2c3e31bfe007c1dd85a30215458e1f783f909113e3e1ef8f8ea2c30e341c98a46a2bf403445e435985860c6425083590bc5457606a8cb2a2b7118c0835159863240e28abc6050515010e0218008a2ab1814144515388f208ac2d45151a2a2096c1318920a2a327ac12b895ea29f0cbc187514d99e6333c0918c28a023147c808514b896a01241874f0f88820f1414c8f0ea29303f466751478df2393c724514587220efc2918df0a28703f4679513fa242087407e913ea283096438351218b2244ea681d1211a0544fe7c28208a27b096c7a1513b843a3f9a89cc58f0e0d3e0e2ac8f829be30c8c14c8df107cd3f161f68fc4a26f099c8235135842a44ce07e8208a263106c2eb512f8df615ba33bc16d0482126c14084e90dc619da896c24b047e20e2895c2230a3e16aa75cc2811d7216a2803c49b200d3ffe2aa8ffea2533dfc2d651278dbe1b8472786910bbe3dfe1ce8f7ea24b30e47f08cc8a247448c28f851d12f9448e4c2852314414486670856b1a11447e1f680d0a23b0a4c19c8384a2370efc740511987c60cdc1e9859b1bbd3c3e1c68f0e98d331a488c8127021e342288ccd530236333288bc3ed07e6114278dc07f00c90de61b683790111361e1b98f1a97cf34ac699834117cd186e6c98bfb0682361a290c59b096617f42f845178e163a7410343e9866a0f1435940c18a42145c060861b07d115be2b7835b0aed3c3e78785769f1f02447c741cb83aa072c286818aa22b1cc400440a387be0b0c15582b90d061a6c35680a30605444e1e28fcca11307cc8444eb787223ada32cc17b0cb13fde1e58ff69ff302447fc4e83871e3a0a773c3911dcd38fe1c58e3e8dab180436a50bb849642ea51fca39147d426619090988dcb156c3725109810602aa56cc1ad15b13f860878fe09fbb176c7ee42c5851e) (ReplayFast.packedGroup 6 0x164410e913298bf164410f808f040d311e69482831a3d15161cc85448947124c2514bf3a05e3ba2483c6c30b4216c2480c5591fd91af62c88f870b5508662c8817b04321af2340c0d5050219c432b81e0818f031c36244298ba6160c2c284290b3d19667128e30842b085432c467f9d2a1c22294c53d0816160a14ec319207231bc362428d851a1a020d9c55f0bed06be1a0829d0cfe14a20d0c48b03330fcc2274197833206bc48081b1032e2fca0ccc9070332317c0d08c42833306640d98c46920f2f2c5e7819b17a524060d78bf1033e2ffa0d7c1b5035e06746b548eba0ba41b409a811f1699236e2078450913f09947fa474791f61d1c05b87f88e8f020447d8901120e0f043a380bb119e400c460889f0b22094489a88db1d8600fc4758371070e09a402389090156156c1db8707247b0c5418651358e8e22c489a9037121144d6460923d0e163a7477848db8102400c44f88c10e8e09442c883c11d860e1c46d831d007e09a47e88908920323ec91287f9120202ec46749018102400c44f88c1247e242412c8595011e240491e82310e1622c474e9134a47f09a4823523d9c62230291dc047240d240604090030d523a94480889f1182041410d80fd02ce3302886ce4f0d36125c06380a5221948e60408f2700aa48de04980aaa46b27f405d8a4697eb2fd40d4819d1ac52fd65fd819117e90b2e16583128f531ea4355523380be025a918c0b7111148be05b8878a45b02dc446522b8eea1f3c3ea8767201a1caa914c0b70e5d489e1e683cf14e13f1e1c88fc69fcb147c7f25225816e23ea8c9c16f232539c673883732442020413480ad0762404c82392151b0e43ec03b522384d24552817d2150159389e1c8843b1d02389c2b64e7184d2020405683b90bf239c430284352026400c023902f0011488604086030abe39c290fce7106e6485290ec3210696486e36392199c8e471290bc399242b008c044428784720a1a909c0d5115948460eb8e9d0405483e0128104a41b07cc06a816318f945ce19e833700ed41de1eb83ba931f45cc83b8441131d482e6a7856b1aad48260408f80a40f020435492058156024c0045085812201ec12980a69d670f4c81e8eb30b9d2d568428b549d770e5c75d520388ce042a6bdcd7b188e35ac0d18d609af7480c62f81911af5480e0c7819718a948060bd81eb191547fe0f580d502f6322a063c69b1c9e031a8eec5610aba0ffc71491dca3fb12c42cd85b0a3f70e642c251f9802204fc05f51f7985a31440768c0c979b2f340d08c54a10b47dc8428123024a2e7a842d1f7170a04bc84251f7826204cc0938b7a96ab47dc5aa8b4f026a42125aac12b16a947de61c8b5b025231726c9c467020d31be1ed83bf1ef930266048d93035231ba75ec55903e63af2063c305018e0d947a751f5870202aa8f9c4b523a547c630291f09dd30204058481392fe02dc4094bf9830a0fd40714bf797ee2fe40d88bcc9d873ba47614fed87223fb272cce59227547161e085928dbb14ec1ca86dca00f0c6c803512d849244b2844c39321113ee61338fb89faf0e247eb516187124712889c39122c144261c5911288d3024c884402988d200a27c6c3931f1937861c98de09f330f4c7cc5057831a415a79dc55b1e753e261ee8f88a303157c3019180a3e3099c7dc84b31f7a168c28184831d2947be164846a9ebb0aa41b28f5d062513062608312a3db12cc2d851eb887e17d25aac12d16a908ae293822aa3d3118c245429f8c320a7c06851e7852a0a4417851e58b1e16b20c3c33d0676061a8f1c4c323a544362f18365221946a6159830c8cbf197c8d48a008cbf0ca432f4fb98c0a3ee28f0c4750b59477e1ca8e68a3bb11242c151db880600028ecd1170a01391614c8e44a3af0f047574fa588f20b6a19cc3391f49475608e8cce93b30c744ec4db58876139a699cdb519e2045469944f189f213c28e9c04923a30cb48e7c2c7061d473618e892ca38b0ef41a151b9867a0cec0c545938b2211d42c94fa7858e3e9a75ac3e11d693ea61638fa8a36f03f40b38cce9fdf059c6944fa388820af27c5c32f1f453a9e1d183009d2301240c04c678a463b44753856e8dfb0f547484415818a319a02dd1b9016a02dc02d8a251f1625fc2ac81ed1fde3a1202dc0b51f1602dc4bf91b90726016c50d85231f0602d450d8f8b238a25fa02dc05b016a3e2c05b897f0f16105403d81ed0dfa28ac7df89b8a3530ca48db4f8ba3720e4c02d80b5082a0f7c1a880b71436232c03d8559066a11040f98ee51f161bac15482ab0cae285475e832d058e46a449851cb843626e28e4c43b0be946ee8dd870a9f233e441a351c78a460e347c191c58dda37bc768465f864227ea02dc0b5016e282c05b865f016a016c4bf8a1b00da3b4404691c38d5618ac8e14fd5892a057232fc65f016e46e41c98415016a3f54512843b0ab207b47f785748cbf02dc20a80b51faa01ec8e2865f1455471605a80b7082a46e41c98fd5072e0f4c2cd85fd1f3214547c18fef8dd6195c7f789b8a38708a481f4fd586a225fa6f5c44103f215d232fc65f13711e266f580a686b30efc1ac478787220ef42918fd51685016e05a8415031a0d448dc91c3016e1e1c3c48a0b143628ac465826103e6016a8e1d1b9072610541a880b5016e282c50d82992386289421d8325057e)) (q (ReplayFast.packedGroup 6 0x4884658c0b70e45325e1c78f0496df2dbc092811919852dbe5be810f16dd324605b889096d702dc4474b2392be09044f54965a166212a4a6c0c5185925261e9834c928711847324941838603222fbc5f71c6124f63858e470b2524ee15582ad1f61246e28a8e3e922f2de45a9810f16d5244e798851d1e99244603a8eaa9133149c7eb4897813e082409085ac85770aac19a82990d5a1a0c15d475398be08242d68179039e1ad603385238242027a0efc1df00ca1d4c1328269047a148c1de83890d6a225c933892306961b243608f731125225e11e826904ca01940ef85230ea60ef41c486b512ca0d2c36486c11ee6228235ac94324ce246a291c26504d2257c490893f04ca077c4ad8e310e1a1b047b9889a83bf077c032875304ca09a411e925d0e9a1d743a8855b0b2a0e2c1e487070ea9077e3a9833f01020994134823d0a4639540328e0901b624444899239240e011c0ef8915122e0f241c4926683bf0cd40bd927719222c8c6ad8897113222840ef81dd07160aac35a8ef09227001c03b491181b61d344868893247207ac6278d21192e39e40768cb08a471d4c13282691222249c491890d0a4607b40368eb7124124463a9826504d208f448889650ab6165449d83bd0712244a49dc26512b524461328911122a1d4c4888265079209a448b85950ab20e3411e891380ca1c1a488c6530ea71d4c04086a904ca09a411e806512220e3c4898957123e156c2ca83c30e0d244e04086a904ca09a411e8397011201d448986d6923b07ac78e49138e9a1d7494c874a92231d4436b893c8ea7020435482650eaa1b5c4a7451784ca1d54054c0871d85019613280651d321d54028920680cb02043548265200a1d4c134894d047a481c05480091292019418e891d2532244c92e893b128101961328081047a246c2ca808f04364a64488806f00ca05e428b5005862a020402380ab076e024c18682931e4d3a661328e99008e1d549034e99862a0204354826504d208f44a68755124224fc4a386d70b2a0c7c18b894f12b225141c5889b200a0a2c74c895b253e3dec242909505d93a661c58e98a00b182c306895d12b607cc7924e9983e6110477b494d9286253418e895e9277422c49d8e991ee51d4e3a8831d0ea5252644b831d113125064a0831d12910586022900502c2025407083f30862042c0af4161808a40140ad8161012a38aa950c0f119114a7e92e8238a53b07cc7e3529b9ae2363c0eb8cb69693027404d8b48a533023c2ca82171fd9031e1908497018d0d6612f83588d3f1c3c34f8f76a52f039c6915295876e0ba2949c07506a54a46135928f808a3ba2749c07524c10d7e2c7855706360b0c7ad849706be3a4a7f5cfeb1fed4a3637c8ff6815b020405680ab008a09ba1afc35f0e15178e2ad85e297470a645d1528b83d605ec9008f1d988203946884c9d87a63c7446d85410699322e64e8c0d033e322a944c10302b94a1e1e3927a990715842238588989f30446908c9701ca313a608cc83186a03ac6084c8381ce03c4641528584ca0a226f2c6571bc938462ce8e111fe54a0e1e983950a6e39ea329c52303da194a940c2311d4949fe1348288a4fb32640798c7ca4f70e2c1a3527981aa07ac0bd80db191549de0bd81eb1ab53e862af81b31f4217ca856c55f215907fe6388c7f03fe31ea647d0130306323a750cea103c149d606e90c50aca1c2219cc005000e025c19c4e5b847e396a816c3d30b3640b2939c397069949c685b8582a4df071430c51339c020d4a107c20f226549b63068288a4d749645db526984ce4552063c0c70695499e2ca8fd09dab157c76a439d8ab63ffa1cdc391063a0e6c709869b0d3e1b1438783e7073a3d021cdc3910aae0e8c1cd87069e4b14742ab8f249fcf0f3c1178fe69fff424425086c50d36393c7a7cf4f06013d8e1ec8f631ffe1ac2932c2591f0d498e1ca853f1d59498629f91de80e701cc733525f87a60eea92ec3991d8538fe2c191fb086e38fa7fec0811ff9496e12c92598e163a747c3525780f20222856c267073212fa64ac52d0a7639825ddc07f1ca92ede12c84a10b2a0c1a483cc4d192a039468f444381ce03d45db90c1177502fe05f90ad088513f648384fca4ab09ac02685f9076a0ee418983810165494e03f806f1ca9493688387969c7f361c0338e3ea0a337fc2319050a49708c4895c60905153f0611f86bc9ae706446b94f39a49a492a59bc08101550e7e2c8851f044607dc0bd8559166e0e7c8958fc10df20d7479c4b378ab2081c7518b370ccd494640f817b1065493e9268820a497492c411524da49a22342938878a49b147c291887a8493092411f82471001492e28e881aa493048460b4a4987d629228b6d16d1e79491e8918a33143e149c4c152459232094c4014fe19b26383c2f84c1d983a3f8c7f08cc0983b30bc62e811518393c6628e8e7d1e3245c28c6c09501552fde6dd856b1b6117965fb85e5231906c60d88c408337066c6bd4d599ab206540d58c429ab3312c0cf8d58a487427c20690f8a48313cc483521f8aae389a8f0c3cf045e478290cc6091ddd44d67198ff6a0db486c740505d84d20204765921f016140be1c78323224239be6f690388bef486438544bf8c0617dc75685f30b1212fc2068e6e9feb165412a8fed82f6145e28b8e309f0f023c10d91329c4b) (ReplayFast.packedGroup 6 0x1d8a107c6fb1f6507de3de8065179a1ef405d8cbb05e60f4c1488397069a14541a7806706a201943de820f20ce1d9c0fb856f0dda193c33d42f3841e19dc83183330f7a332c8898065230a0a4417987a10f9a1f0c3d783bd053237c46e3856b1b090bce107867720c60ccc3de8ccb222601948c282f3052210ec6e38d6114c2376481a4a61800e0014530834b1bb31b24360855903e23a0a6b0d1b50f8119de65d83d50f7a083c6658065230a152c10880bb20ce41843e68d6107c6166c19c808103e219dc3aa826b200135861fd83f70f9a152c3eb84c50c2a125c6ec4ccb80ca2f3265dc0650f7a2f341fe83f100ca1ef41078617197615248c28ccb20ce1f546ed87c0999702ec3de47698a2a34843b44cbb80ca315403291850666418c6e880bb20cd325e2c883db05863faa637c081230d307e0228b36841f1ef410782f381761e7a107c7bd0176083a109ccf31a6a04546db420f8f7a01943e78c1f0f5a43c419887d50b22084c04782f30df2198c63787550482083a637c33121e21f5410982f307f600140858c6e85e70f3c2c88291052a39f42d6851d08da0bcc3e04c6f8df2393c88787d7016a12cc395826b008a057a62ac3d121f5307e032854b0f9e1d0c220831707263dcc37986891dbd2f3605d87ce977314747d986fb1cf91ef63c580650a961ef45e683c317712f3618e877e97731e4c3cb8b6f8aae16541c8891d84aa1c1a3dec0650f260e4439c854b0f7a1e3419083c31de91ef6589877f0e721e4c18e87bd0f2a4234475c6c90f7f1b047b947bd87e20fdc22887390f26110476780e120fa1d3a3ddd21b07cd1ed602d871c8ed7166c19c4631812218c23b1c5ab1c8e3c1a39dc3891be11aee1be872a888731548218195033e2f321f4d0ef11d506c65b78c31183e044c5ab418b84ea0a120b0cd7b02c206c46ac41619af6069c6ac40cf84a6095439940798c0606ca032c0790f76152c1f487b500ca0a24304860d0c061f6c3ee87bd04aa3da405b870b0e5a3a740b08f870ead019603c854b07d21ed414880650886033c3b287c9244202dc39240cf87e2033c0c5876b244202dc38c418b87ee038400383fd031605ec35d8749123a480235dd22104ce02dc00383fd03161c5493c871688870194221854b0f0601e411e855b0b2a0e3c35d444385221e7480487650ec5019603c8389047a152c1f487b50f061eec1fd83f70886176c2ca855b01c202dc38387bf063a019413287a10e76128406a84cf0c1a32ea3dfc71f0d770c7438346af838e0a2a221c54b07d21ed43dd807908861e9c9108517816e1c7a221c33f0a2e10dc2214517800e43fc3ee860d213e160c1458d87038e01da221c31d192e1a1c364834a80f3152c1f487b50f061eec1fd83fd000e00141fb83f10f9a023c306879f05160a2411e8743031603843df924b0faa042c06685910a2e14fc0e387c11caa361c71c8335071601e484f872b086e0dac3eb9181009e1d5401c80fd02c62ed42218bb886d7156c1b545178a960fa43da83f70f761f343068289000e0ff40c580e10f7e492c3ea859107e203341fd800502161d0c11e879f011e1e0c1cc829121f2160c0e885851a421f5c21b85550f820cd41c5836b00f61cac28b826501fa12840b184cf19950dae15583db06d61abc35887110d760bdc18347bf8e860fc43b380cf25151e0e1e183cf07921e0a3ddc7bb07861efa3ddcc6f0f761f5a3dfcc6f0f7d32c610f8ff698df31bc37c86c50a960fa43da8cb107860c841a58e810b260a443ce90970f4932c6804876724961f541e7859298df393c63787bb1c621f5a3ddc54b07d21ed426887ba98df3f0c1e187bf89a2152c1f487b50f761e9c84886c71c8e1efc30485930fc51efe3d384d107fa001c1fb83f1031603843a4844f087e4a6a3ddc3f707e2113c87f47b984720a2a3d9c3210f661f8c3de808f043e31bc7fb83571cdd1ed63bf878b05221ed43ca90970f72393c58980811c6249323dcc78b063a1e14362834a8f6b1e2c3bf838f063a0f042c880b70e3a020492682551fa10fa61f480b50f690fa605d854b0f761ee43cd87d70b2a0f943e68399010244742aa83db011e1efc3d682c3079a0fa43b38ef103d219ac7df83630d710fa648887c107d21c2c2ef47bf811e08442ca829120121d9c4888e550f82019c1e490f10faa392c38586231c8e027c2d6802b08da151a3dec5950b221f8a3ddc2450f361f5a3dcc0bb0f361f5c71887130cf208443a187b783de05d414047b581761caa3cdc081220d1e0e14887d5212e1f023b8c55f0c02398a2a5c54b0f6d1d9629f8d208a97152c05d87828e4705c468e454b9cca1c8c3de8cb10f7615642a587650ee2020448887b5071a147473e87030dfe1b3476c86c10f6e0d2c8b0856d056e1e6a391c7b71ac21ed41de837d0e4648fc3df87710b2a152c3b282311d4a3aac3dc4d618a960d443b24d5b8a2a34861cb92928a971dc41fe8007031a06240c68cb10f7607b40bd8d210f7a152c28f8d609a430df4391923f20121efa62ad04321ee064c0ce8c54996334843db8cb10ee2356c3da83c924961ef42c88e990c1a180c3dc87bf0f6e3aae2ad8255210e1e6a74cd24b0f7a1dc40478289047a09a40ef8e250f7e3a742ad870b1f55399639180b70f6d356e14883951a4214fc9494d218ee21edc3b290090f7e)))) (q (q (q (ReplayFast.packedGroup 6 0x69e2f28ad90346069c5e94755922e1d54616811318351d560928119197d1d3e1e083911ca23d2238bc7550e2e02ec3a747178f861c5c05b87548f87013c02381df1dd11eee12492448f431e848f84799864a1e623d9d0f11df11ec68788e588f5f157c921473b83da24021dfc3bf0e751e9e1e192268f4b2c4402746dd87a21b723d0d0e3009d1e7e873804e8f3b094c8d340a3862e028a3ccc38d1c891e0e1c68f90849f0f6c127476f872e3e6214fc3d1053d1d2e1e58fa489d30e4c6f541b38ede06ca25fc4e920f60d2a0d9c6030abe490c87f839903661d2c261804f097d1d2e3a58fa08edf099c910876b8ffe02dc48a4769816e26aa3aed26f22651d6e1cc86168eb309bc0ef8274897b12f46ab4757808a483a3a6c0eb0e8b314c0968b5281d31d1407491f701d603bc61b47458e8a49f407880f519091d166068c0b01ee304a074c0e501d24a5a369c71d0da51cc680990d9000a00946f940afa41e041404a80ae8e3b1c74093813316c22e1c0a38b448e3b1c746438d51028e2efa38ec12516ca05045d846d38da630540a08c6c8da7302c61d814717691a2e42488410a3a211a2a5c3ef1e4502ce261808104d6013492a80b306fe3cb228bc3890d4913264ae927911f9019626487d4809f013c0328357816e1dd2032c04f0eea145c027835700ca152c3b740658ab201922a5c04f0e2a1d34032854b063a02041c8856907860f9c7ff86c50d8e1df434d8def1c8e09a491f8ecb01621dec1d8803321f6384c3b9865587463a220e4c34d03920d3a1abc04f06ad04ee09d872a80cb019402787748a2f013c38d41f7877e0b0c2c78f6480cb07dc03244c5892e156c2ee4489892e3d3a0fbc04f03ee0d5e05d876c83ef1e0c2a5804f0ede07dc3be879b016e1c6a0fbc55b016e3ffc38d87150e9904ee05d871c80cb1de4027c065009e0d5c3ec87cf03ee04ec244872f247e1f842a587150eb20f0c7ac87110d9a42443d14489984204ea1abc13b03ee0df40fb813b009e01942a5872f07ca48fc3f0859501021f3c1ab918704aa0e5c3d187c50912077c79d90f10f61122614890f321ca1ec40168ba28277019402781f70a9604ec3ec87cf09120e5c87d83a9076202dc637872e89131f7c1ab821f079e023c2c88291052a1f1419a838906960a7436286c70f62198c72385ad08da02dc397871506621d641748e25076208f47654357863a1e8a09dc065009e1f7c10f83cf011e152c09d8c550f9e1ec47fb8c970e060d5c1afc6cd206904ee032804f0a961f3c3ef83cf0f8a0e24067c3210f75013e2a5804f06be0f0c1c8832107ce1b1472784890d8e391c03280cf02761f8c3d98e7d18aa2f3209dc0cf009e152c0fb835f07860e4419083e70d8e391c362869b07f60ff41fb83f1016e164c3d287310556020438a82690eb602c424d8f66819f145c2a581f7019e013c1af83c307220c841f386c51c9e122419983d5060a04ec3d3430587c61daa09dc04f0a960f0c0fb80cf07220d7c19083e708760aac03291850d8a393c24486cb0dc61a6c1fd83f7098a04ec38a90d682770fec002810d0caa1d7427483050276341228bc1f70a96033c027835f07860e4419083e70d8a393c244806507f60fdc8c28517087637442ff80b7098a1ccc6e780812006195228bc7a7247e145a244c5951ea10d7e02783c30a9607dc067835f09121c4436690910f41122605b872d010248fc3ee8557176e1a2a1afc0cf0a96013c3ed848906be1eba345d0030ead12262c8808f07220a448ac829d0d8e0cd472387c323ae1da473e435f819e1f6c10f8591009e019462a8a610ab21b4c0f98744809f033c0fb80650a961f34047804f0faa16441e7821f06be1f5c345849b0eaa099c24487c1071a147473e86ff0d823c343a144898faa1f341fd83f118aa43ec3d684890762325c2398ecb167e094c395468b809e1f5410f83cf0b22023c06787cd00ca152c1ed868b0f8231543d6831b049e4a32345c04f0faa033c032854b071a147473e87030d16419c8308edf0f3d0d7e3ea83db1eb60d7c38587ad1c8e31542d584c98a3a1f02027c0cf03ee013c3eb87990f820d448048766809f1f342a583fb000a0fdc2ff923f226e1cac2648755009e126c01c8bc48f330fec06787cd03ee01942a583f7098a1f5c2ca84971ea21c2c6f78ed10ece08c48c29067043636ba3b5d23f0ed51d462ab8d5a8e2b020480140cf957e07dc2a587150ea2033c2ab90d6819f435c1e183910b2a02dc38f831d019e1c1a3a8c1f70102400c1f28065157e1c548c383970ab2152c03281f7157e0f0c38a891d0f4e1d443ce82511ab6244c18a87991f6a1e9248ec3f701c60c7448e83f707e2114464c491d87221d742ca891c9933356c3a480d503e6110464c4d5b872216548a04715a4460fdc93480e3016e0fec002810b0e2e1c54665c0fd0f792afe0fb80650a961e7c15583931996356c3eb860524d21cac03d85590a960f6c002804f0eaa00e4842862f157e1ac26adcccb0e5601ec12985590f3e0e4c1ed8d610f5a0aec3e0837d0ab21cac14887d52456356c7dd4d61a1e231543ea89130f81332e04090030eaa488c12885590fae16549354c6f98de32ee1348eca98430df40fb4bcd8f9214743f14a618f8614743ed47bd81aa058c638467799d233140918c20841f083c72e42f38a3a) (ReplayFast.packedGroup 6 0x99c10f85a30b3608e4083904d19e50d5e4d282d1816e207a111ca99201a21fa086c33b050e088c2d0859b077208d4168810d06ae17a40c28ff10bda3b2c42145ed8bd2087c0bd8ff10bce35a430083cf07721634765884510763a043638e470b5a135c6894357821a166c11a833b050e087c2d0817b03ff06146b6410d85a20e642cd823506760a1c10f82230b42168c1dc83b307c6204c0408ecb0d5206142f6826b021a22948c4890f01aa31cc654813d03fd0b461ab83af0b3616842a7807121f60b4419d828704463c9c85c873b0cc3016c421435785a2166c11a833b050e087c11183b90b1a491c2a683572172016c420884300da390a2a8c0b7108d0b46111859b05a2491c2a6859b046a0cec143821f04460ee440983578cc23b2a168c2230ec216842cd83af0a9e01c47938812850f088c143833b05a2166c11a89b912d226f411680b7104e07b42a842d18676088c1438969045a0d5c4dd859b046a168c1dc89b9016e209c7658771010217b445a80db123202ac06a8f9d195231cc09e8c7e850f0d5c1dc828713ca02dc65d8832850f0b442af82870c0a16843ba86c3213d0b46143833b1586279c28f822d079e0ee41da858d075e32ec41883df011a2ac44ed833500da3b4435086ab1c6e1adc31586ff013e16bc01582d108da3a3c4e74ab1877232ec418808d0eea0e5c03d8ab11242097456c80a70c5e196c75e88bc95b30ed40198039231e274a558c6050b460ebc1338ab0850f0cec561828715b12ac6259843120450a1e05b82870b421c6c5584ac387722bb21abc22315860d5c4b48ae124422042570c58b06af088c5708af115c20d5c57080b7158643fc85690c1124222f40f58efa95c32b0c1118ae1137248844184ae1867608b419d8ac3079e16345708af321f214542d58af783ca20a2579d22115852b86111859b07720ecc1f18235104e02047658399116a46242f4826b195a035448c4ac386760f3c111858d15c226f44b4851f045a16ac37f86c1158626e2578c0b713712b861dc8ae115db25bc65d80b710212b8619d83cf0b1a08b456c89e70a3e16ac37f86c1168622f256cc3b919762b6411683cf0b1a16ac28f8b1495b31bfc3608b1515870e448d84ab18d8643fa2a9c6630df24712284c25301223892264ce47224110ce2d08184850f180c134859b050d10c62098ad886770ee42648cbb0a12088c2cd89bf042e08d426480810aa616842d1858d07660f8c0c2817b1ad210c411e826b1bd224dc19d8667191a196c21981e1073207b451944318862132628482230b362b0c51485a10b3616340c28ab113d21f5485684c89587142411185a10b3602dc4248ac304ce06142cd8837101a49e43fd4ac38a12166c05b8837044621241e185530b4201e4446818502f607b45618d6295b313fc563c40f081a0d32561c59b0ab216840c286051112357c68884db09ba3f1a55fc0b7106d154e2f685530bce0a22558c9e911062a7c10b8ff88aa717b4111859b0772154c76588488aa7088c2cd85528a13166c1dc8ab10a123b2c4114ab18b36088c4c28269104614262cd80b71351088e2cd82230a1202ec4d4450987722ac428485e91d9514262cd8277046a088c1138509156202ec48a896f04d608fc6cd4ab184462ac2284c223044e166c13b823515620ee47658081048e142409c85a3077217a46dc80ab1f3a33cc09e8d34956302ec05a881c886710cc07140bf8022108c09f80be91e705ec45e46618bd236ea2a8c3b91d9617a46be436d816a02ec440422386da166c13b82350cc215441114661817602d42a8883084470ee411180bb03d23b2c13580db117a248431bc0d5192515461b6859b04ee08d411185a1030a396c0bd85e91ad9153e1cb8e1c88630ee4765436d86da10c2284c5ed0bce366a218c59b081302ec05a888286db0db42cd80bb13d10db605d85a1030a166c1108277046a05ec2d1859b0b1a07a411f8e871aca199c2f6826b0cb635a40f0895d0677051c0a28bc11f3a334a0d7c6630ce105460a8920e829f03b415340bd8862053c06f400d817a2b1c85b80bd158e10240d78b050cc22bec5808aed066e0ddc1b68af30b0e03dc2b5800d0676070c561834111e5003605e8ac715da003455884170c6d0cee05e80d1158d06be19d833706ee0db420d81c50aa2153c2df8588801b003405e8ac7081249bc582866115f62c0419b837706da45cc5618af30b0e0d040d6856b1341003605e8ac7081249bc5828b010cc22bec202818d038606f45798ac315e215ac0068509035e015c15b8afe8cc30cdc05e8e03158d18de0968b02881302f45638af715da41940958b02854f108c8fc41fd881613dc22740bd95e602f457b812315d902f65768b1115da2b6457080f1167e2afc19b812716060a9c57d800f081202f431b866121962bb413f8b0106f207f40e3856b16092cfe8b98378962304945584ad983ae46e45784abf831a06440c38af08cdf0db48b344a5884a42d433784a494c318ec310803c923b04445cf411d823a24745b3811f16f5247609a8121198104765c28cc9023a34c248bc917024a04b40898c24922f245c5ad810f16e1245e08a812716992406092812d15b51f160d58d728f870fac1f684c68bcb0e2c74d41a786fe17bc185419b8bca069c56c8bcf03562ffa0b0c1611ab235ea0b0c19b02c1)) (q (ReplayFast.packedGroup 6 0x38e428b87f11175154e2a988990fde402439a4899a01222c23f7c7ef1c711fc60388f268fdf019c047821f07824024718870b0e22188c366809f005648e402c88a7008e42444544553810224243a488b31c72019c01f823d1d0e199c71b86a90dae226447b41b9802e004c1c881b90aa61fbc39d88b28fdf004c0408017072206e42a9873b04aa1cd448986a90dae22aa2a9c8a3118610860f68f0a837315641e0916b0372230c39b808120062b8445b8fff247622e20dcc559010224441c883c10372147439e88f711aa0954383831d247623920dcc21f07220f0473e87630df21c0c72786cd1db238c41f388f70aa6237a00bc013002e06e42108741810209a473880b0884348843a3808112220f3c21088bf1176156428e8e27116d1086040891124420f3c13480b10e82156421047418b4e1474481906d11a9108610f859107220f3c73e87630e061b3476c83e7084223c446c8553856e4582210ce270642011c46941b9879e020413480b11976024c04592210e8622f447d88f90b22087c2ac81b9115a244490a88ef070e147483f876283731d0c1e7851f04320944025889a802f488c009c0130fea02ec3f481b90842005c3fe445b847a0862210c5f70fed005e3fb821f011e154c3f587f70782005c11e825105121f9430187f907224714361870308421fba00bc7eb0fee0f0400b86030ff20e4436187ef238a389438187e508431b348f183e706421fc200bc28904ce005a0dcc0130fea02ec3f587e9011e10840dc86f88843004c3fa80bb0fd610843f485a71cfa145422d8af315e21f9c1cc8ead0e7f40243fe445b9cfa145405d87eb011e164439f870b1c621ff487c915524d21fe411e87e508b6389433686aa8e7f02ec3f58e7d0a2a0f042c8821f0b5a023c74e8def08b61d1c306828923f60a2c11e8d871282082408d8115187d116e1e083911d120f9c3f9839700ea39a43f783230fd910863f4808f0d8a06e63318e4f1c621ff48aa9269047a005e71287e48027028485385a7014206e405b88fb15e61cfc3a0801311de01d400b434382f20b2e74e8c5e802f005c28a825305961be41cb8e6922422382165c66318be05e40e7c397039d005e05a88cb0ab2087c1e78253012216447dd8e7d11fe1be433188d707261d8c83f88f924d2389444d40138ab2087c1e782530122164403d83df066a0e3428e8f191cfa1d8c35e806b00d21be4381817f0c5a198c7c786ad1db24214104845b002e004c2108343080a00020dcc0a1214e2bec0dc82cb016e23fc357d00911590b2e1298591016e23fc2ad82cb11f23cbc385847d9c8e4782165c0b704a616441e7860d08fa47ec2c18375086e112446b874307321834641855d07fe0dfc47f808d00f60284929891111de0cd41c5828906d609d447390e120420b2a23ec60d043e164429f88ef15fe2384357847c95ff14541e784790b5e1c0c76c85e511ad11f61cc860d19061d0c72f8aff08fa494c6c3909f001200bc84a854695ff1d9429f9261096f3b242c141b9816e43e428a86030f5e094c2c88743215a226c57f88ad04463a1c7b5866b0c66421401c88e7096e14b4477806d03712bfe3a190ad113643e428a821f04a6164404683cf0daa23e471284750cc61be42d741cf839e1d740e84afb816e02d44654af395e62bec852873b21512bce57988ac95f702dc3f34af391fa457c3fa4af1a44a1fe2151c2a306a51e26185830d092a00cc3c4830695db061470a850f23f52b860ef8717007d2b660ef803e95630b1c77e4a3d83be3b2a44ec17302de2272479c9171872332408c8b848f7733746c0812117211ee647988ac8f3b44dc08346519bce45da124c2490f76094412e88268c4b18943288d19032230f2328c1ab032a30aa312cd27185a067c68844078c4a442214dc3991de5002e203800b0535179e1f58b3c8b4702dc41d452b817628f2289c52b0a2516862d085a31cc2408a219d1031acd0ece0f5817b0677094406a8ea08447088c08686050b361ee2143d12f1cf9088e086833b050e16842c683b30f3a088c30190f921fe14540c284330bce06e2219c3b919761cac85687f524f2201a0dcc21f011e0f3c0bd8253040e199c33586630ca218a437c81b9013e04cc2d7422386760a1c08683b30f3a088c1d783b9197616842cd858d030a10cc2a78067043e023c1e78ab1209222041298ac3840e198c37c859295630f3c28f8eaf0dfe19440f68e4088671534219852700da3c6410f9049047235aa219ca87201a21d2111c3b91976088c3e690ad086623e493c89588f3b0ecc1dc810d19760a1c19d80b70f3a1cb439d8887215a10cc3fb927910111e7619d8287021a0ecc05b83b919761e7439d83cf128741b442b479d86760a1c08683b30b1a180c87c85151cfa1be433191011d0d179e0338bf51cf2315c0c98c4887670cec143810d0bce0eca361c3271cde3fda2f3c3b91976179a2f6c0b71029179e1e780b7103e179c2f4ce811029179e90d881e876704341dc8cbb103a0a1c129810d0bda180c1d783b9197620742f385e906760a1c10f808f079e168c2cd858d07660f8c4d389a50ab208e42c984750df2365c33189431e7a38946ca8d99122a15ac3ce45ed8bd20a2408645e986760a1c08683b91976087c2d1859b0bd2099c2f680b70ffe08e408391428bdb0cec143810d0bd2) (ReplayFast.packedGroup 6 0x1a6605790090d311a9e1948fc68d331a640b887e88d3308c430488350fd203240fc894c8d2b096448181670932383c69d4665a2a220c2057c5c30c120a0c30585bf046240249479013015e2b8412f818311a62cb40b3811513da07b466e4631914e30b216ec09104b60b72100c201185a06241f780d08c4f07e40628171019230b216ec59505ba19947a142dd8412081c0bc8b3c85a3050430582310c4e0b4412b862682b3095c0a082310b16023c89b87690c4e162c0a0823104ae207489b876904b605641ea83d316ba0b7448d46278b160504118881d04b6165410582830c12170c4d38f430e163a7410480fb019217922f6c8e51a6d17964788ade84af08c40a085e504ae1da22f2c1410462162c89b876b01fa059c16dd137208e17fc6678b3f21a605443ce915b1c1e30fc36c871c84af162c71883c3028208c438886cd1d0217b20acc1410462095c2c5808f0bda0b6c3b48159005617941968b5b0556125c118858b0282207412d85e5062a082c4568171087e032408c859501f608243338e9d0d0e1c2c15e835b060d1796144823100b2054445680c902e2046216dc141046220742c59047226e1dac826807b0c622d6c163832d034e1c245228e0f0f7a22b20acc2310282095c2f682db062a0c7c5ad828902b20164024827482b3050411882c70ece00bc004807f067a162c40e876904b6082c14486d716ba0f240ac89a70732395491980511d6a0c342db837f0b0905663b4808f1e86155c385890d0c461dac04f815900ce0dc404442db84620b6c45680c902e210fc02b8d412196313a16dc231171605c445642578282162c11882db16ca00b423b862716ba095c3b591370ed217b41c582d90d221b1c81a881d04b60b765b28b5d08ee17b4192802d0d4e145416c868f05321da42ca8049011e0b746e482a100ae2e9a16cc32505320b6216ec76907ba2d7419a8b65079a393c35b82c10bda1bdc192829905b21a4c3438e372212019c1c584bd1eba178426d82b884af11dc01683cd0b16023c0a08231041604e407e8167026e190432286630c521a5c76c903f0bca1a542e7915b04ae08241d182dd0682333212bc23d208e095a34ac58d0b36095c7c345e5879a050411885150bca17b2313c23102822d9423b802d07c2162c047820b066e0e5c313876b01fa059c09b86450c5240fc0338e771cce16dc2e488ab237e2dc2313c39708ee00b42c5808f028208c410586991cce25240338297207e189c34a82d9064e0c944c6469984620e5c5a2833707c216dc2e4833916ce01c48df88f30ca2040c00442db828208c45b281410462246c5ad858b011e082c2f6832508ee00b41e682c305b61a64315903f00ce2d745b3c3971e212d7640d80b7133d246e0a0823116b62d9448d85ec8ed31da4412491b88ee00b418d838b16ba246c3534b65902e02dc4cb4b5d85560f24016847705860a6416d8e3b0d2210ec363911b134d17b62f6898c96b7266405b881884af095c12c882496af156c4864b0b808e453a48bc91716152d3e3048288828348fc2c58231028225aa5a5c08f0aae24320a0c1df05060204132896d01b605024b8c08f121925b6082920f004e02aa0a0c0fd19c6333c63c81d7027e050466c8bbd1a1a06141fa83f9008e133a4b5c08101621d7c01f490d8b2a03f412c91bb1f551d7e023804e8b1708c42c58811247e25d44b783c3169625c42ab8715121a1d7c4b58fff247625b25a5c2310b16204438a80810d520414486875f0c122d2c451920702c6014408c458b8462162a5a6c25504c220425a5d0b70c32160a5a2c42f0c3225225a1cd1f022a416259fd11f020d2cf6469811516590d3630c834c965b35bc6c081951b812c96087811518d52c46087812516e9046661f8ccf02322e2a585c8f3161604cc9244b0b969e046c5b34adf95be30c2583cd2521d604cc7638104960b43ac5824ad196ba044c613406380c6386a0e0c1c115a12c1660d811518a52c0e44c811517a12b466ee80610a2201dc1e985ce8187043c87581270356030c6844abb99ae110a557cabb15a22aba580c127171a06445c94ad195a2049c592819116592b465858191160d2aee55d8ad115ba04b45664ad1832204cc5924acf959e2b420cecb0116062f940ce8d10960706a40c88be2960330b484d8bc89127224c5be4adf9a72046c6614acf95be061c0ca8ace95ff2d7c61f811318512bee0968c52958306ac0d68bc915822d1c8288113178d2bce0d48beb024a049c0878b4b180e382c5f041b5981206d40d581ad17a906d65fd81b518ad2bc61f683ef1e52042a481c0fd04b2413a2ecc4110bb1234e4698d1e91e323c4631810f19ed23c608a901691cb36fc08a8cf4915737fc08381051f8a009c45548d59a3e36040938c4c91a734f40ca8d14917306140c183f90006042a061c0c319c206a40c8889903823062455c337077522a608d8be8914f43a465f489997be2f6c0938bc691272e940938b568fe3095448947ef87d63d1a3a4c08900fe072a39ed1111cf2160a39bc08f0d791cd600990aa8be717cc4498255114117ce128825f1185154e2af82230be5145e718821f226906e60dc801722d6004c28b855312121d2492e4553810224441e0874724ba0a4c14a804f0e6e1cf412a855b07121c1c023923c8a2f06e400b916b0026154c46087371146))) (q (q (ReplayFast.packedGroup 6 0x16e43058e8b1f9e11ec2428e1f11720362061c60b018613fc31384f28ed72d44615812d18891c263b587b889e7182c3d48e8b0192015c48b40c38c163a2c73c87a909e60cbc02780a30fc2030c221805701463a2c73c85b70b960a241bc8d87155e48e4328870904ea040c88b8bbb0011030e3058e8b1cf2030c3f0c8b91c2a1bdc48b47a98c16141c257858b0f5211441f78e8b1cf2061406147a99d1639e457680c38186028a3cec3d508a2236c20690188ed705ec85246fd9c121bf43b4d04116d11c763aa86fd8dfa189237bc6f703091bf60c8819515a10ce6027815907c2011c19c46f7830616740018ecd0061192e07682a7827e192c153450582ae141236cd20b1a51056614a81588da71b4c679812916e91b4e089811117411a7634e90cb0da634a40728c9e8da7039c950469d98ae30fc07590cb18291a6633b811118691a56674810f1a591a368a6868d233234d2346cfd3022230fa334c293052a0c2c0274665983a1994334811102563092334cc39023e305a332cc1d1fc604c489246438c8619945bc812b1725199609a81291a49190e68e8b8f025a35e22dfc293052a013c19785be8c63007c70592030ba9189e7078153051117163058331090a37fc281905b0df916fe1858155096a00a4186459f804a01622c5c50302aa416c02c4531a2b6364c2ea44f189e2312c66d810f1a3913c62788cbf0246306a278c117022230b2257c503084e141a21bc3d30b3a14c42e9415985260564027437d86fa41d4091812916bd0df65d08c61024a34d21b5c66522a2201c12c888486af14e47db411d823a0d5c1b5811312390dae1ab8ced02522dc21abc12b025a04545b642bb800600c20c3cb031791036648b875508860aec0c38ac101b10aee0d58af28187067412b8c190186064c5814201866e497a0d9cc29164a30fa0acc32f0619050603691c31da103665688c3c814702bc118820b0b1605040d9859502b2036412d80b70146269c2ab8201122a41347c386691d3a190c3858307176e12544cc832f0a0611b42428b65005a04dc0b188ac840306cc11880d9016e056405781410146269c2ab858b04b6023c2ca83dd00f612bc1008387072e267c4c68335079213c41b5848506ae2d9428282bb096a26621b5c37d086e140c25a836b16b513c6198832f16ca0aec5ad44af81b202dc1188159015e01ec0d981410146269c2ab858b011e16541ee83f3095e13c42818331065e22b4064898d16ca2d6c0f98393079a00b415582c304ae45fc7068ab689e312bc11885c90b7212145b284f10a0a10b4215898d115a032462783171d222662278cb65065e26343b78b5b07260aec4cf42018462036405b8201115a0324240c0e101d10df67bd8b650a0e13fc4c6832f092a2d6c34f83068403036405b823102b202bc144807b0366050405189a70aae0df41ee83570402054c06488ad03e6095e5828630840308c41ab89a70402095c1c9898c86af120422842578a060cc41978b65131a2d6c15d8b5d07a62b1c2cf8eb284030fb422840a3846202dc1be85db05120804941846b133e0cd413a855b0952140c27f8331065e10dc5b2898d16b60a641c580a281b305640578231028206cc40e910101b21bac36282890e32176c13a825710420804941881b07120d5a235c399190638a48ee91fa86af0f0c1f383150a0612d440a909116b5095e118881d07860e441f382571ef610dc77287e684af20745b2832310290366727866302b208c40a0881d07861c642c5808f036616541ee80af0416082407d8f4310420e6464192831036156c19a83070d6e125416080d90b3e08042358e2923ba1612100c5cd0b923de20acc23102820d5c2c581410366176c12b8159027209d434a41598462056448a41b3840244dc2cd81410b1602bc11881d91ed6383c0d980fd21f243fc2e48e2d01c618640ee8163209631c407388a683bb1f9c05b88ac83b317141188141103a44dc3ff8719015e095c26b881f03b21c2478f85bf00ae140a0ecc2310b8a050440e8257103e02bc89b87ff09ae162c07e84b11032205418e84f10c4e337c0ee81d918ee2fe466a4627846217140a0881d04ae207c2588819092a02bc89b87ff09ae20841c883d90b1603f48189047047a0c7415584f115fa1a343588e9d0d3a3a9c7c344f1846217140a0881d04ae207c2588819094e12ac82385ef015e44dc3ff84d710421c642cd84f1066216fc7598b6500563cd440d45c5a26e05042c580af04621dac05b80fd09ae22b493a87bc8b7f08c4064891689af44dc823815122b6383c8698b3f24ea1b4a100c14104621da2057c2310bfe02bc10080a10ed2080405b80af0bfe1824305823115422a7431388fe85a3194c4f54201815e170c2ff86090506182c2df85c504620b4426b82010fc200fa2dac06d07921ea4768420184021f7401f420183da02040588ecb04021df490a839713c6272c21d8c668403020405890130b6a400c3ab8b07040116d604080b101921d5c58244d7911e20e40bd81ed0ca621f41cb8b451cce382416ecd111882049c6ae42d1815e17fc1188141104902be057858b011e0b42057c5b50b86182430585bf0b8a08c4057900905060b7405b89e685bb082c16e869904c207b446a8d8116862ca45938c4719ba414c26b8d828d3302dc4f240af815e182c34c90091065) (ReplayFast.packedGroup 6 0xe862ca8e312012267c3858e4723c2492c54442f7929e496c7ac42b19516180c14541af847e08340bd8281035e081a0dccb3b0709012e809804b016101f63d881b90ace0bdc05d821b01020f0c3c28a1d074e01f4948892f12da059c158897d24ba287c1c883e70d921b048e088c8856303f40c68233198101f63c283c30f42288c2ca90090ab61c1c4be839124ba287a000c3a10b32000403e82b10d590e9e19489fc85ef159c0dc87b10a8202ec04787bd0a8608dc04083c307b228842c88877125e094471280fd16ae19ac3368a230d9a1dc450f839107ce25b46798ce515ea17ac1d3818119de0bdc50948778f0a3bb23b8c7850ee21b54300892f01b6232411a8f128f7b02ec878808f04363bb44978b57144617f4726809504651ec60dc82da8f43095411f8a2285b702ec05b88408373159c2a081b905b6020413480b1247e48843d0808f07861c54023896d0a620e44392859114820f9c36286c70cc6391c2c987e112a11c96547895504a203f48274531951a2a4c4a982510a650b6e2a0856703721c943d080b710ee21e41c882db10f616441e191e10df21c0c33186cd0fc20f9c402832123c621a216dc3d5226e17fc40280fd02ce086c16d82310a6233ca16dc0fd05b51c963d090f921fe1034301808f078602dc43b8725215a3e84402823d0f6214cc43d47b1816e1c9485686031e123db45768e0f11a51e86302927f0f6202dc43c8331010a1e8443d88050b221f8446a86668f631ec49108399016e1c9436d88ba837315042b387bd037221f404083c30e2a240c5488a95072223d41f386c90d82470447b48f595220c8447a8a7892071c5404083c311560e4471887110d9a0f9c52088f58d52011c3d29204915716541e18a8d04aa156c8438a4a90fb0f0c05b887710f221f42ab859504aa22aa479d021112f162c02c41b98ace02142b185410f7a0f0c479871503721f244ab923b04a229e452790910d8a198c7c341b9810a023c1e18255201238c438586231d3a391c0dc806711ea087c44b48f581021aa43e38ebf134506e6718870d0d821c2c7238e9d0ab6402412a8085011e0f0c47a821f18be16ac0dc81790a2a240c0e880cd121a0fc456c490393423dcc4c548f5952629347b988f491e702dc43c887b10fa38c438688d58d8206e47b988508f7b23543de808f078623cc0408e390e2a1aa44818715010225b411c80c900ee11a448ec0511fbd240e929891b0436240a48dc7c90011240e718855b0e16243472389550b262542479c0b7078621ec43b887d11e324f471848d58f7a2354472c609010238e438a924b12da036c5a7807703be001c04992390156011c2658a411baa34040a28cb291ab02dc43e8595016e21dc1e182550ab622ae84388508f7b02dc936860d010a0e6464183c311aa02040ef928501be25b407e87bd1155235611e827510fa21ec8f98f6910d21c44366909110a1234e89b80b716ba201443b80fd02ce05ec65e48bb84724412455c1b911e9229e13a926c913b3d647d58557151921765478f59152d158e2ca8591152d150e10f8211144114ce2c98f851c490dde12882c99eb2165492c4095a27614cc2a1859b07c643c424283d50f66158c72b83771d2a09b416491ef0776025408247e7808e466a3f0c2511f0d1d3624284188acf159c3a647c58daa1eae11185b08acf02dc41787150acd1d362b380b7105e247c1e1874d13ba1e744ef83910f560f9c36486c10722470445d47ab8652270a3cec3c32442278c37287110d9a3a044e1474d816e20bc3a689df123e1dcc3ce89e30f53181482e479d8ab21dcc1e1923b13863ffc4e8474d816e20bc384c7731c7218341cc8ec30e7a22ec37ec0db0d331a74074469587aa14e473d467782ca2272313c3291dad17e606a81f3193d17d605b887c878b07ac1e245d9816e21ea2e2c0b710ed16fe2af85f88b1700bc0044567817626da2a0c54114d6162c533855714c60e441e1856710ba27342ca87ab04aa1c1c51d831d240e011c52e458b8ace21744e6854114d61eac1cc90091d8626522bcc1710be915062a0885d0acf02dc531454194c6150405d8a088a83273491f8a6914c60f043d5905d0c0a29948368a3a8a1711dc8b444f389e6089c108897289e725a410f8984895f011c23dc15900110ad62588181808e0cbc1878181076e47d20e0c2bb00ed040e2ac8fc681b319dc06c81170d29036634c8c588187142c2b340859d4a02142e280c30c163dec2ec84851d16070460c80a3066212bc87883d504ae0654634820505d20b24235879c810b030c3058e8b01b20a2423d80a309e6189c38a8e090a82162c2df8153065e13fc7298aaf010a021c8b98fd9056a0e14081810b222e15e431286f705ba322c38480c50e991bde37b876b024e1f1237bc191032a4152081c0870206335c2358c9c8a83382448b8257183243cc15d807700360654384928302ba31a407484270a821142313c60b1d16030c06c828908f6189c48b90f3057600c403b91191e4e09d2313c60b1d16030c06c8e0f020e041427f911719ae3b2484b44f381b6055c86584fe88f7182c74580c881b3030c3058e8b08f6387c2dc876f19ae00c40858fcf01461bf43aa40c38186121423d8e1f0c163a2c06c86f71d163f3c22180a281b3030c23d84851c3e182c7458fcf0146110c05180c30b9a)) (q (ReplayFast.packedGroup 6 0x80a1acc04723a10cce02386ee8637126c18042f7922a149c4ae42db8442089c4d4424f9cc23daa0f2c1e5002e287405d8a8483cb005c0f28a1f01762a1a0f2c1e501760794127894f02da091c0f8855913b6084414086750d823a14523424f83ca093c00b80bb10ea15640f892911516276c887870d0d823a1491a424f816a079600b824f1446286c03e8391206a1b1472781e5125e3d644db41e5802e286c03e824f14460e4481a86c51c9e07949479183136d093e00b8a1b049e24bc03e8327002e19044db424fa522079600b82db143504f630484191dde179c294844e80f310fc2854017827a01e40f280170c1a4a143844017827a005c2a0807903ca276c3b989df0ab2093c4f18715123e0d6491d89d0849f1dcc3d4413d80f2021404781e500f2488c09e80170a8249b411e910504161834942831b15c104f617b807903ca488c00b854106661c542b1808f15c20d7c11e8283027a38c43858e9d0fc104f62b1808f079a2a5c3e48a95149e087c91d83910646423453c86c5053a093c3318b0d027a08221afc71515c202043549013050a082c48d825906350cce0478289051608f40ef820b06372d5c89f8a9685ef01e40f292230e2a023c5448a8b129e087c5ab42cb85961c2a0f2c079010a07942e242b1865e452a0f2c1e50bb60ccc00b8541056202dc0fb9014856321d472481f789921c2a0f2c31b09ae01e400b85410c0a1e7c93481e5056243fc06d80b710a220143f99241064645720f2c0170a8207940fb922f072240e43638e47224217620fbc323016e21420f2ca890e4649a489f894e80f307944ee807903ee48fc5488595150a020480188e512a2496c44e41f783ca2774547808f00f2020400b8541200617d44a841e580f2005c2a083cd03ca07dc4ed923f13c6005c2a083270102400c4728ae113be12641c88557206a3f6c362823d0d360bdc05841f7802e15040f2807913c202044ed832706be278c0fb89d1070e077c336891e870f12643ce874f13bd0d7e4ed8081244209a44ef80b1072240d4362869b05ef00cc801804715c2401c4e841e5870e07942ed8079002e150417b88e51c6222ac388839106bd0bde2ca808120060bda1c3c1e500f2005c2a085db0102400c28b87c712aa2174804871113461b347618387206a2a220f2c0170a82079403c923f15160c9c04090030c82255a0f2c079002e15041e6853124422a5c10f81e48a6301e400b85410ace14c41348a970e9a2a52298c0812006023c1e6896d0a621d34392456795161f0481b40798ace17143808079002e15041e687a110ea0c9c43a87b1245e492c804881a8f632dbc43a47a18e0201e405b87a1150e492c804899e8f4302dc89e870d0d8223bc88991c08e03159c2e28079002e1504380851710f51c0603c80170a8202dc28b8a8880f317142b38079002e15043808875100a1dc619386408e0301e400b85410ee21c04320c02d043611dc07e8167026e190432286630d2e3dfc3f04701802e1c042a04771816e253a3a9c0d5196d1d3610f83910d8517d6128913e80f301e489b831b8bea2a2a03cc333002e0c6c02484d70a8217141e6821f0ace16440f282670986057c03c80fb1fee1be438186630d9a082439186c322360e44525472384a621d20f2ca8b149e07947fb4701864e0c94523431b863629d405b886886370c6c199c5d915110c6e26b83330b8a150418d83cd043e159c2398c97091e2d022e2d05f13b50c6e18c831b1509159e2e28a8488bf157c849845e89af0234047882e88fb01246ff815e885308c41ea85390832121c21442b18732276c3e090ad0db6253c158899e85f302442ca825b0f11005e00b82cf00fa276a0ecc32d00b1046e6bc81271895005e00b81d9059e01f45428a8b011e046c145860b0c1a2a24543821f0aae0be443a890d03be0a1217cc28b0c1a2a1c2ab860b15120f3c10f8595011e096c7dd913d0a2a3d4c38586231d3a391c3a9411b859e01f400b8a8b03b22a1408d860b0506183454382f910ea1f042ab820b011e243456c42f98aae2a241e7820b0b2a023c12d913d1f761c2c74e8e47041216b407d846d022a1794623856b216e17b208dc2cf00fa005c545820b0b2a023c0ec8a8505f22a1c718825520121c2c4cf8e9d1c8e1d341048a89079e39f42d68515022a046c2c190b7187d0be60ec82cf00fa2a14105808f002e2a2c2ab890d129e16541ee87c10662021477691f3151221d453a83cf04b644f438587111d3a391c31982090b5a421408a8b1f1a8e0be4359401783b20b3c03e8a8522ae0764167807d150a021400b42b195da49e447740178c0a0b3c03e87c1151208e42c886d524d24174543894f10ea1f84333865b1d7a005a0ecc2cf00fa1f04158847d151607648568603129e09440b380fd0b322a2492584d7199d11f62ca900908f90766167807d150e0ac42b381d90bfe44dc0f68fef129d159e167807d0f822a242c891e10df2198c3f0894f04ce159c43a80810095159e167807d0b22478437c86630fc2253c13387010dc618b423a808f0562082c1299085041200cc07d91e302be29d424a8567148d19b602680b088fb38c4051870b08fa2a222b3c31f1b690ac6167807d0562159c5434599811e0f3c2994567843623bc2a1c1f30e450e8604081df00950ac6167807d07420ac21d3cd931ed5) (ReplayFast.packedGroup 6 0x2a264c55d0a2512e630187ae819715a406544a59eda129c25591fd009e38a2147c28f127511fe1e59128873f19a427e417d82fa2c8a1b6ce110ba10d6e2b48f38867708fc1cf42c9888235fa122cbfd01322e720a3c2fb028e1292110c0811221060e13580d6801f02ec065836d001e032c0c18a8683770b0c2c640d38ab6165432b86631c9e079c10480d3060d06be2fe902c83071f3c90440d78b4212e2065c0d7016a02ec00780cb10ea20c42c0881d030622141228595011e06ba0c1c2770c0216ac1368552819702ec0c180ca835f08847f641838306176c0ba808104ee1aa41378ecb20260ec41dc83390011060e0ba8399017609dc0dd81830f3618040a58ed4830709bc3eb803e82eb307c04982c881a7034c07d8fd4819709dc3e0925d133e23bc776894f048e035406589db04de05ec06d8c8e829718042af853b0a7e14b472b87aa81af003c05a80bb029602ec05a8581035e207426480bb016a16040d7881d03d2035c23888830fea05d40c18830835f02ec0d7858101021aa419d87cd0dad0cee05d847f01021aa4294833b1242307c04982a286770d6c35742a38eea00220d7c081017606bc3eb8f80837716041cc81851c2a38241f791df054506be04086a90f361b5a0c1c08f0b2206ba0a5ca8510ea23bc0a58a8b06b6276a0a5c7c124ba267c11088ef02ea06ec040929113b6253c047823f02f6035419d81e10b22197454486470bf63db493a8495029600cc0558093030631ea1adc24b06b516ae11191ec8b4f0f3c39b4581873214fc03a8e930eca361c841453b872a14ec22485808b1b0c5c79f45678936467a039c3950a7e01ca25bc53f0eca3a4c25b41f59cda07d22b1c4b10b6112be1ca853f0eca3a4c84142cd859a12ba29ec4a10d3e427229ac495161514ce4ac80d511f114c64a280d511c114be186804e8a1727ac07e895e88e30e5429b8eda88331184245435b84220d6a1edc04f204109061ed8f7c82db48dc257400f8176003c0b6821113cd07be046808f1069003e05d816d06da003c12587cf13ce38c438986790e8e07bc1408eed0481003e0b6800f01762a820b6c16d08e2106405a80bb0987207480488308813181c14d416d816a1064007912d04ee09c40b684c30812181c777829b0176361c39587f50a8a070c86581ef120d130e2d38419001e44b413b827106be07bc0b78d1e88e302d4007841908e111ee73990ae88e302ec442446f80660c3a20cc16d001e106419f827701020e640448077000e0d2220cc50b24a60b2604080450d5211ea127c7d724b9093638b800882fb0934122892082db02ec127800f02da05f44d28221098607a44f2808f0b2a05ec19d88f8849f05b423780bb12b105b600782c908e2093c20c80bb016a2074110824d02da14ba127c47108de02ec1274471859211bc007833f04ee09bc80984708a5f1b940f48efe8a5309340b686e503763bfa164c0bb08de003c05a925308d6142c403824d059220c2285c08104ee09bc058875f24b911be007846f0a16130c05d89e520122692285c0d7017613b63e6925c81af02ec06b44c381762a72237c00f08de02ec05a84c3103a132641890091109130e19f8081008a02ac049847088ff0844110896e88e302041cc90f488df11c410880bb016a11bc4184471801e02ec05a925308d611c4418912d06b61fd2238d25301024a3c354823d219e0d6c237c77524b911ae3eb8f271109106605d90d086b719643db4349807e3bb413743478b0a38642c442f79f960d1a16dc0b7110d0a361ea859b20e617542e9847f232219fa007c00f06da003c05d929104824a444ad89e701fa02044b6874703de32fa120c16512b504363698d34801f003c11380cb8c02157c13b810d0b62129c25984b1213e13b4224804f08d6032a11dc07f1f29032e11d80cb0cca04245aa42278f3e1b520fac4c3009e39820ddc1ef03d222b20dbc211044e27a2007c0bb001e09dc0dd810d134a06dc0b9c5fb02e506de03689e504220f2454d852711f207d40db41bb801e05f61cc87cd1d86035e05a887e801f02ec00781bb02fa035a0dbc17b0cf63fa4326835d06b637920bec277021a05ce0b985350732157c7b7858882e7157c8fd40d782e6003c0dd8277046a0b6c06b81b71a69035e13b8399046a0b6c8cb817d01ad06ee0b9800f0732157c2c2853d0b12132413b80b50e5609b47d041b782da093a007c1730832142c05a85fb05b6035c00789e9135209040bd81e90d0223f2007c5fb01ae0b6c1e481b7103a1c9c036800e836f17ec06b8277046a0b6c1cc817d8102022406d8e0918fe3474689921303ea1ee206bc2db0792257449082f7122a05ec0478fc0801f149c12381e905023ae4338867308e611c423786570c9e37bc0db81bb068e4a1c1a4817d001e3b4c06b828c8a1705cc2fd84c9079202d420488071062023c120853289930e643cd8ec2883305cc8cb424f816a201a0b9c173099202ec05a9291049e20c440e81e902f6106226bcbed1c12346a20ccaed1a21093e1cc855f031a0a6c2c285150a7a14bc1278211044e1062127c3c9016a220c418824f047e1c1433c87b70fe9132694885fb0992089c20444c9817605cc2fd9291016a09dc11b8d1d03de1fd220cc96f053627a2127d19d0b561dd42c6824e870f004c47e435f80261fea0a4c14903ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c8f241f983f2083c54d42ef9bfe0ba417782a507da38321b1c4670b490bce2ab858f05e50d7618f8f3e830f061c44c810f11510d4e571883c869f0f248b886ab1c6e18ac37f809f074a46521a6c00f108a145c41e42cb9c620954165433b936e26f428e89be85a3382c346429f8bae480c332422b87da042a107c47714e107e623a847914d907765aa91e91fbd05060168b9e8097049457d40238282012c0f8896f011e008c5ab89150e2a07744568085134a05c42a18d350c12269a0f8c0a304710776011804b1352163c1e7881d011a1d9c03d82611c921c2c38687110c46391c360863323c23f9c05389a5132e00cc1988059131a00ac017809f00120774033807f1ee639544d3404b83e2008c02580c9078907c60f881410472182401180c9009603140f58c5683e307c4011820f03da012c06280c9189507c61078141004608e405780c903da315c062804b809622f20d0c39702d310bc1a641418046003c4bf804b1371032e0c88b768097023c7fa4023801e008c515804b019626ac30489eb15da05ec6b181eb11fd032e0078a2b009626ac55180cb002e01b429388bb153a08ac3818ed9250e2952065caa30096003c515808d019622ec54e848f047229cc23c83991356050421780d10c320fbc1a98ddd086505065398479005a2e7c0a08a73064a29520a0c3cf08fe027c03380571805032e36e80d11176032a07cc02f0dae01fc2c540cb95462a7423a8a55135608e447f80c5087e31740d08c5a809726ac0078a2b1542012c1688016809726ac02580cb001e28ac1cb8b45028203e44d54141815e2a8454e8a55087623fc229841481f32a8454e8a55087623fc22980c518b5032e00780851455012e55089ab001e28ac0468aa3079e147c02580170a9a01b40a08ed114e61aac71b862b0dfe027c11585a900562a7423681330a8e10bc82a404b93562a84551851f009629cc8a98a550dfe1b04065404b872e26ac5508aa30a3e0f3c1e88a550096032c3768623013e019c2a7834f053e0fd446d88ff018a07e42208c5081970e4c7c1404b8a3e23fc06281f92342110437686f31c8e18fc2d4812d01f1008e4d5800f110a28ac04089eb009638e40118e0902d2142c4b6817b0c123362025c00f1456012c0f8801680972a840078a2b110a02043eb804b03da27ac0bd80810a1625b44af82510406199c32d8de30196382466842a38d3a1cd2140cb2b02b5092e0f68576848f091c24c84971259091e50b84a1126508fe7048d628423096429e404b84ca012a107caa113ce40244d341ff886e07fa011c1391c7228f47fe804d009e008a0fdc5910d4907c64f589ab0ca62a820b7c265113e01348144169910a2a8c4f589ab12be05ec12885a70a3e149c55080171c7201c423540bb879e38d2007c0bb001d02d628a851d1d760792007c0b5001d032e1cb9256801f05a43fa80cb049605bc00781fb02d2032c0f8835110ea0e3441885951dee110442941f1801e05a406588831c961c343608f7310a505be06581690985032e05a80cb042205a441841658936159c155831f0dbe198c34d902b1f0d032e05a816902de032c1a888750792003c1c6888502ca1fd4418823f0a7e21fc8d684fd10be21ac0db8852819705a440e816f110a05942cd872b001e032c3fa88310ca621d40f8887f0a4217f481e85651e3e11447fd41f1847e15643db853f0ce20d746f24165801e05a40f88277100e091c13681651a3d05be05a8169041e05bc3fa420f801e05a40f8855911060f3c44287290e4e0cec09c82a31062023c2c8823f041e0a0443a86710ce60e5c03a86570cc6391c62f82091cfa16b40bf84590a2a146c7348ebb10be0eb4658887f09660ac4435824106c62c6c0f3842509450cee8c980b502d2220c0b4800f03e2201c12382810ce2198c418808f1c490a8e05a800f02d2220c418833b103905a605d81690a66003c0f8928f047a089400782a3221e1c4c33c828102de1d0c77642a3983e024c04086a9054514ce0b485db010209dc13786a90a62404c0044531809e011c0ac87a482d302ec0b4417d847a4a3a0b4c169252202043eb8eea82d302ec0be81692326089400785d30196003c11285310b3609dc119835103ca464c0f885330aea08f47904533a32607c463e84530a6641fc691453184ee464c2e24169801e08940b4808112da179c15a85410bfa49d41a8800f03e2464c13b8c7d012a14c22a0c00f03e2464c65f4169844a02044b6919304ee08dc660800f0bce150407e81688a83003c0f8892112ba15641078221129d14c62a0800f0a6217bc44d8947129e06dc49f45ef81fa035445e45e7a32609dc11985d282fb257c0b2850b02fa02044b6827704de330a2ecc56b1a5d174e0f88d1c8b8b08dc30b8d348aeb15641c682810cea1b042ba85c520fe23e22e2c38d0a7e3dcc52841b7871a110414c83171c7905a611089db124222f406a8169048e06dc2fe853ba4ea32220dbc00f071a06dc4f4851d0a7516c61f28293052a013c88e8047062617bc05845ab87a23aea2d0ca531ee623f22c6c0d503c115c62c791e0826f00b423b81368a830f241e685408a7f47046fb87b68a7707c4781857088df0b04237420f878e083a1cfc601073d0d6e1ad924e8a5b19a481243578c0e0d5a294c9410eb9144e1c68f2489fb0214367400b85a6) (q (ReplayFast.packedGroup 6 0x27b40408911002e18ac0f988be85e70f0410586ab0b1e1b542ab839108ea479437c87031c9e1b342ee83e709b20bcc28546d58ae21be472787150dca248a355c3c113ea15640408911002e272c28e8e268a5b164407383c1041608dc35586d50ab638c43858e470a5a25c438a89608dab241455380810ab207cc4888679002d1aae2fb86ab0722164438a91c50df21bfc33186c10fc2470445046ab878224240b8847523d62962296d1950a17088400b40b587a202d2129c277046d039e11b825321fe12e439190fd01ce24843ba86d5219627940b389e908ea113c45e8a490d55039e11b825321f21c8c87e81c52442494c1c3822721fe430425c855f0c06113c37383f71492142c48b825701ce015c028858b1822256429683c48e4708dc1298227046e094c87c81c50c0643f40e384b9244243fc2af83991caa494c86083470dce0e041fb8a490a16245c12b805700a2162c1888a3f182202dc1af470582ce05c444a4701871242fa32cc3990cb11bee05b88268de3058c65f46ef9f9a01f21d3ce0f074d12fe190849b097d1a7e28085eb0a0d1a2e0078a288cb70cd41e386b2819f0f0406745ab8a2a16ac345447f88f200b41e783e70d8e1a447238f7f1fcd0d5603a8354887b145428e86ee8593019c03a8f19002d094e16482530fbe10f481b888c887b0b2412980b7153d094e1648253087a18149118d89016e203434f835e887b094c164843d0ef640dc55f443d85921bc421e847f0fb640dc444447f8cb60a0c23f80810162011c027903688ff20341af825108fd196e1448269101a17e41af443d85924a44444835f087a196a378c0b704a70b2412986051b12257434f88fc84a70b2454d825312ba059c4ae88fd03e6035485190c118f9094e4f487d5206e220c1298a9b04ce23f423fc17103e6347a164c2c90de211fc3bc89e70f522c5223fc6f10c0a0f3c164820b011e164423f922322aa362411e80b710161f8433586630d9a1be489f85ad10c611b4198850310ae12c4848886e88ff023c30287cf0f5222048aa8d89047a256c712866b0c664214019803914f60cbc258919b08fe0162378c2c90de21de44f3903716291bc616486f1016e1bec3ec9037110d1bee1e791c50e061b34740885704d2020435490130f460022378c591011e0b241058a990f9e40dc440825323c2166437c895b0c5a198c1339085041200cc07d815b82b62cac0af45f983e61bc22bcc06700ea390c00b42c9859215e430286fb2446362440087e901b617e237dc5790c0a0b241e792231b121bec3808017072e036c1af85290d311c061c885910e011bee6c48591100e1f8433386c10df6005c03a83971b0e036c1af85291fc2039a37dc51d10a642241af46ef8b56005a2bcc6fb05921bbc38283cf106611d43f484fb0af220a2384ce2710511c164188775206d1bbe37d86ef0722164416483cf04161c1400b8075072e0d7c27d85591dca1d8c37685151c8e39a433885ac8e0b0e44380c20b0a3a465437f86c11e1a0d7a377c6ef0df709a44b546ef85920cfc43f446784a21662164c2c908ce02dc9348921117a1a7e06d920c88cf02dc16480a10f3e49a434f839701b6004c29480e9222e041c0f9875504ae03e423340e781fa058c8258cbf01ce31c234fc2c924d216441ef80a1079e005c19a838d0a3a01ec2ac80130d9e24fc84486eb0d3e1ab474b82c105523e2c4a346cf8fc23a7c75e42c9859202dc4f288bd20fe196e229817121410b2605b859101420b2419f89590fc2199c32d8ebd00250b260508267067e094c009845314a207cc164433f88ea0cfc00b83970a52004c229907f01d205c40708a491a910cfe23a833f0a3a41fc009845302e235248b68d4c87970f2c64b46af808e0ccc1c080b086e712c428140d78c0a12cc7dc82671f7a035c1d7837286ab0f441aa421581fa0852355c0d5190d1a7e2c8808f0d6d090618b82410d1e1332340c00f146519fe0078a2e8cf7003c42446798a3a0f1c7d986fb203d19d689686408ce738c45084593906a164c43c467188ea11e4430466d8b2a082232cc1c50cb119760998c308cb342dc2c3465385521e22292c00f10811466007883a851f149428c833507160a3c7c4464f8b160bb205ac56901690e961d2863e84231654108464d84b609644014641a1762b4a0b7c49502dd164e1e38592841f11cc10742f7878e0bda31fc3c7232918ae1e3851d071a3ac22fac935127224dc49783c70be30e34179443187d617c21b9c373086117c61f984908b4b1694191831913f517be1b8837f2125179e00790b08ba7003c51642438486210a1e2ca39078914be14982950a5d171620580cc86172b5458781251571069e18581a705663e7a2d2c9ff062e2852115c01f045603322bac00f1265159613487348a8703b40758d768a830ec494a414188f2050229fc00f119914f60078a248a67003c498451b83ae32aa261c4c30a3635dc0738c5a8a4306a46218193179d06a60c881a917e1146e83584c28a17364c2f844c3994a303c07a8c9284c3095413088328947109c2088450892f32ac651834117b10b46168837c88ff0aec29642a789ca0a9a235c015029e004453044678816124221bc42d1e2910ce49880d5119510968cb88cb144a05ac49844159416286c14c89fe878b4264521832514bd0e9628e912e841f) (ReplayFast.packedGroup 6 0x2c306804d0782039c1478013055e00f405b80a1911e216c050855908824a72157c0db055e0b6e08390d5222e03a2157c0b71996203a147c28301ce4a3c140c531007d04062bc8b6a809b002c07f804d051e04020abd0b70026380406681cf082e005c27f84bd0c36055c14042ada13e160c0e38d86851f0a0c00981b1040e07140e181bd1c02033485b81cf07d6005c07084bd0c360a0607b80eb196d081e34c814d023106c602b81b1216e419428341b18d321a74282417f8732320c009815f81c21a640e292708203002c07f82890c1a0134073820b0026056c12a815f038a070c0de8e01019a42dc1bc81cf07d60fb48bc841715d203842a383d70ca204020afc3c11f861be48f2846d112604b432e415b80a2015c0ad905b0501056e0af8e0b23b238320acc4cf0a0103fe02680e704ea03fa08cc11916222bfa07fc00b009a49b41448fdd002603fc0ac815b01b6016422a84f901d24354080415b80160a2407390d30062007401080db01f607140e181bd019a42dc1bc81cf22f22ba483b41598512483c06d801b01f6033485b841702031eec2f680ef01ee320207fc00b01ce0cc407f815900b2434c06d80fb038606f483280cd216e38042c583eb07da140478d84cf07622ac207dc0fb0bc903fe90780510362380406684830a8d013638a804c81f713d4074404d8102002c0738531009a03740e381bf1dc6098206ec08112da088400b803f03be0a0c07e8d0f199e14740b18746809b02041058e550c1a49b40e3823d009a077a050c85b063a21ca026c0fd06ea160c4b6844701ba38c46718c7924221c2a01ec4b508fa0ac2005c00b009a27a4005804d0d16002c073804d1546095401e8a9f1e861c3436085a0807b002c026858115120f2419a80e71546095454d83770142220c03d855b011e16541ee87d30fa2082c718870b0e1a1c3c3888e9d0d661b8c319866d040e0b0484280ff020205fc0198a5307161ac415482ab055a0abc53e803d061a0c4c30f8315065a125424981f90872139a050c95d0faa0e82026c00b01ce01344f580e700160134147859101ce002c0268a9d01f62a848f086f90cc61f840ad80a1067d056e4af87d70742221207dc04d01ce002c54e808f0b221f5c10591e10df218b433187e112be2b644429175210a082401980fb02b60a0c16d8383213e196434e88fe85b739540e381c311fe1a742c1428f801e28aa026c04d046d05260078842809b0134005820b05b621fc4f2825b051e2a6489e80bb0e1610f47238148851f0b6c005804d10fe16041478a84812301ec19a809107160aac358917f0c5e0bfc842428f93ca156c048825b0f96163c1ee820b1c623eec3858e9d1c8e196c336912101fe04041478a5085b7013400582db1062451c2b842db8ae23f0c37c404d8016013429e800b009a039c4f28221150a13b454c860f2202244a026c04d046d05be00789b8809b002c0b785711c6601320b7c221002e0f1c4784149a24229b2026c58f0ab61b942628f57124205bc4e9400b8292013400580b70cf50526073804d001605240bec00f146d0526026800b0cfe003c026800b137e0134005800f0786052451985570b2a039c1058221140a0ca421d90870ea205f42fa4149801e1e5492e404d8016039c0268c91009a002c91880e705b6183c026800b157e16541e180b7111a155c144823d02910b6e026800b01ce3244026800b24622afc2c08017077a165405b855b04aa05268438858809b002c07380810292183c0268aa913ee1c544b3896d236d01360a4800b041601344f78aa5011e155c486871512c501360408911002e0b6c4f9804d124a059c3bd803f139208f4313404d9ffa013401980c713ad0b6e040837703be02c401980c7251e011c4a541498016039c1cc82db05e605243f18ec285e70e6400587db1d850b6e1cc877b1d8505260a4808103be02c40288e390e62070c12a81b08293082c7ac849901fa059c12c870b0e1e311c74e86470291098635485310011002e12980e705b6002c13082f3069a16ac35544359d0220a2179c2f3086a1ddc92e44358b1e156c2c080170ae21be43818e4f0d9a1b942ee834b03be125418a8669007d0bce3be925c84c30b6c00586fb049b1db492e400b85b60f04105800b049a0bcc2fb82611c621c2c3888e9d1c8e1b348f28581002e0d2c18a92530b2202dc7c386710e5a23cc40442f38782082c71882550e16188c74e8e4723ca38e4033808f0a4619b2126c0e7049a14b42c883c1016e4784162c7030d9a3a0442d424d81ce09343ee925c849b093411e859903bd09369298081086a1c54233824c8017039c005864121ba437c2c883c10ab6421c2d1400b81ce184c16d800b00331e3492e400b85e6023c2c8820b0ab638c412a85170e163a74336800b071212dc03e400b8782391c8f284591bde188c84383d90e0e0c8425b808100fa395432d806700320b1404f8ee10cfa002a179c79724b90b6e17982db0c561aae05b88328c57039c1a685ab816e0f04285caf70ae10d3605b883885b70bcc07383c104160d3428582db1c621c2c7238e2323ca10f405b867085b738c43858e47238a0b6a285cb6b0a1614b605b888a8a170e448e286ff0d824704009434d81ce0bcc32083c1041643747b4870b1c8e388c2a8805b0b560d32179c0e7041614b411b82f313e2))) (q (q (ReplayFast.packedGroup 6 0x40808231078600d44d889b70ab200f427e85fd012a26d486689b2807b09bc4e080b11ffe011c4da403580160d4404080dd018e040435482310416039c01a803d0156024c3cf8008807b002c1a8808101ba031c080820b0462039c01a896d001617f427e80fd007a017407d831d00aa340207dc00b0bfa08c404a89f880bb00b418c8b7500a6340201ec00b0bfa08c450989fb012a281c14c82a119f500d6005823101fa02044b6826f04a2234406d803c8003040400582310e020f6410589bd0f1e1e4450f8a03078603f4047833504a203ec2cd84fd0bfa025450c8a0f063a0aac161802d05320b5c1208f930d1e1a4c2cb86630d361a1c71b8f6304060c0418182b91dc20da402e849f006a100c035800081f726f4128826f146a02c42ad866d008e3a7407d8a188203002c1188935125e24a408084fd0bfa025449690cd1255040648c826f127202c412a8033008e0e6c49640c781ba002c118835102020f0c0f280c7137626f44d881670876472425f8477136a26cc02382c702f9031e06e800b06a207941e18101046202044b680c70d5204840ab804701560edc0ae817d03030204354878d02ff011c902417d82ce10ec1948e810d921b2c3718f01092a0c4c1548f8c82bb024c0adc77f0011055e00582310cbe0d2c36486cb0d821b8c0ab815b02ba3dcc466415d82ce126c780415b801608c41a88701142e47044634157801608c432f834b0d921b041a88701140247044624121878603f42e98a030ee209441948e81141e1b14331869b1f0e0e8c18d8a19008e0cb416380b1061e17ac6804101801608c42ba893512520f0c2ac832908763f1c0f98894818f185413780b10066011c26580c7020233e44e04101848e097c6e240c78aea24e449780c71259039e1e183d901fa165412c808f12e219b41b085570cd63a7450186cd0d721c2c84882c10bc214d450c40dd801602044b682311caa3c240e1826f0162014448b85c30231034e2c591a4807b035463a400b807a037434580dd007a27a40738aa30016040438a888304b6165407f8a7d14a6034c54483c90121034e06e803d001604043ea87151106081c54f8a53072601ec0738aa30aae27a412d808f0b2a082c03a891100fe23f481081f30882034c75186eb02f215cc28a81ce8203002c01e80e701ba2a8c4f4859512ba499474e870b04b204044538f41153d040601e80e701ba2a8c4f4859512ba499474e870b0016156c12c8595060e2edc24a818114f9037607380dd007a324407380dd007a05f407380dd007a0404555803d01ce27dc38a896701fa02044b6890b03e61bc2080c0e701ba00f43f1925c81bb094c01e80dd218e03740808121078602dc005803d106e22342ca8557072203fc43882550e0e0c7442c4121851e002a080c0dd007a431c01e800b01ce229c10580b7106e20345a5888c81bb03740ba800a81bb08dc040803d1222005c1de80dd124a156c01e877b247627247ff89d681bb039c105810101b903ee3858bb681bb14c43ac803e807b003c06e80e7007a055c550800b01f603fc53f812114e600b41618a5507260aac18b874b0d2623fc3438fa28243039c01e80dd001628ac07d80ff14fe0484442807b02ae2a842ac917507be0f3c4f5808f0b22082c21e8a5511fe0e4c155908903e61bac37686630d5a391c1048b09022a16ba07dc0e701ba00f451581571542048444289eb12be03ec2848a8b0cc6147437c8e7c82af0374073803d14561f5c005820703b5048606e80e7007a28ac06e80e7007a048455089eb0b221c544af822114aa2a2c3f088ff0a3a199c3609088824300f4073824f01bb037411b40ff85623aa402484b51bfe38840ae40918716024206ec03d05e603742c780e7041603fc4f3883122ea3cc405d870b087a391c7f389ce81ff002c01e82f301fe082c12a81210592244c79880bb002e1c2c28a8343039d048606e8255011e0f3c2c7820b1102156c71882cb1f761c2c38881790a2a188c74e8e470c6619b489085ad210a04845378033013e0cc4033805903a2056c141815681f700f4073836b00160e5c29482750026036c14482db01f5037610587150442005c1e3817f13ce271406e88bc82ff05fc3f8895a85ff02045f942f385e608da156c00f0f15081e306839924a60ab48658449040d0bce00581db051f18341cc9253055a432c224828f0562012425a8dff02b90a3e02782078012408423d84a92511076e005860d01ce0a241478274838b125425081811429024603d855b066a0f740488f2a82ff082c080c08f16ad00f6073803d02fe04041a641bf801e212a080c00f02fe00f400580b70b1e0f041058827020220d42ab8391214a20a42208763087a20ac191847e82ff05fc073803d0efa49744fa8eed046e249c01f82830bf2230a0bfc253044205fa0dec31d143105fe0bf823704160f0400b800b0e2a156c1c4858f037a08f41418f690e0e1c2c18a80db1c8e479431f846d0e8e140c28384a30d3106f638a80e7050105fe01e817f049906c60ed8ffe82ff020492980e70e2a0982080c60d02fd037622085f0807b00f411b404d81c21a6201ec0dd002600f40df800b0512039c13a804d0b22082c08081b1040e07140de8156837f05fc00540dd81ce020438a82af0a621aa406e81c7037e403a157c715051f14c492e403d8506) (ReplayFast.packedGroup 6 0x1b5c08c80990e2a00a40bc826101b6020c29883c3002e153401f81df050602a415791c7114625cc4ba81f30a2502a61e181b1238e070c0548993212226720e1c559043e14740e1851b0cf106c61e1874701aa06c405482a483630e241e181fb043e070c4d7899b132206c464942618a6208f401f41798466441204cc001050a099406d80290516183404089110c16077c11e8017078614c491d826100de3b8c234803300a205e4157809913ee27241cd89d68133147404c86a315f227644e540998136026405d8b8f03e6230a157c9c713ea0e744ea417982f20f0c0e180a9054a0abc06a81f317ae026c64942af91da23741cd890a83870e241e18c5f0596070c335851d0d9a2a0c8478a58854b295c8488a8081531b143648e4f0d8238c4555890b1ee6296a014c02908a61c5406d80a9054a0abc06480e8855f22bc4829009117d0a9601484530e2a02a415283c301b6032407482d90be6077c15788b31212237c2ac81ed00690abe0b383771182189c45b40a98e2a14c404086a9000202a4004846900a20aba174c4d31a890abe040896d0397033420b811c81531c5429880a90002072c234875712390a96014860f02310816888842f20890466119828a80530abc014839901020f9471c91730c12071438a86a90e7a041408c80ab0772024c03b85371bf6113c2c1411980a20462014c2af01021c5401480ab01260982014c0810e2a14c435486d700a2015402387150a62020471c83e500ee00fc90b82f100520f5c17482ed040a0a94701909507da160c7ce82831fbd0bc61cc83f50aba073a014c05122e60bbc1b1802907750bbe11980c91fbd0ba67e78df90466247216dc68d0c620df2166c6030aa505b61c8842081070cbc0b6838101060b320b6c0470d5205b216cc289015e0a1216bc23305090b2600789bd043e1a02161c4850bae364c08e428f876239d2138c00f045e086c4df4269972e15ac5d9425b97ee35f212cc0012209094e1348156849f0e2c30e4247800241c20e5c001039506a600085448347068c0d441f1800207c2120c001004508ee1418d1c8473005c29242378002062211ac0011d19074e00081d283ab00040ea41cd80020732119c001047108c600082328443000411a420985ca3e5a103c59d0991076e0008aee83a3182421440638006018a0e7c33d0475071e00080c8838b158476e400b8016442a0e1c21f0b4d04f6042813c83030634567417d96e62b4205fc0ed017d05967ef86e916a9057e297803e82bb07cc2c6415b811e086c486415780020a1209bc001051504061ea8dff22b6041c08290d3004e0bc41f68201054900060078001001608c40ab81370202282c007800b046200044ff813706a2286c0ab8f09144e0f2427e815e826f002c1188001001e055c7848a27026e4a443304137801608c4000800f02ae3c245138661001608c40078001137214cc07e853d02ce0d4450d820b02b6282c0168477026e191434b82d913fd056e0058231001e0004299853d13fe002c1188001001e26e40ab82511e12289c21d8167055a3b0c1b8833302ca28520abc00b0462000400789b91456165412a815b06a2286c1e481571086057407f8a15012227fa0aec001001e002c118815d144e26e42ca85330d9e232a0abc15b02ae00040058231055a3bb20afca15036e232a0abc001001e002c118815d144e055c515415d801608c4007800106a2286c4dc808f055a082c20483991b0e1a540338a0b13fe101c81f415b801e002c1188001145626e429e83511436056c513838d1c621c3436091c11195056e0058231001e00041a88a1b079228ac4dc853d04aa1654156853924a6056c421827113fe024450a815d141610541508477064a36f42e18e3e82bb0f542c582c7065a3dd20adc00b04620004156925c82af003c2998557137216549328e9d0e1609640e283068203002c89d81c71b0e1eca07dc3150cbe0b1c7ba40dd865226c204ac92901fa26c2000c00f012a002c11880b70002037442280ff107e20ec1a8852507861bec07d8847219a424441e86c5235a393c42586411e8503ee00582310c0e0d5c0af87ea81bb002c1188095016e0f0c06e884710763a0436486c11ee61faa06ec00b0462025405b83c30df63c24425883b1d02031e7e186c4812b003c04a405d8b2a017204ac00102ea025204fcf7311690256040800b06a20f0c000823125224a3c60f86a90e0208f40498095013e15640ad80dd018e26ec21d832923563f1a06ed2910ab228c421d8329235e3f1a063c00b04620d4438085950e0e421c0c0865e813f26f45168a3514060ca493340958002307c04983b701160ec404086a92522002c1a882310416093472a8067007a00641e18e810d8a1b1c7278623207e027c339802b1eea0cb4027800880bb0ca474090870d9215541b286871ea900f63bf925c8003003c000403588761a9a000c035001608c400086fb16260d4405b8525007a212c78484fd0bfa211c41f8095107a433428c403d801608c440180fd011e082c326866d0cd63a74314870b1e86211c1cc84091b0e1a54033903f107900d6005823100021bec01a8f0906a20f0c05b81e5108a200c42380fd02ce20ec21d8329239212fc2368477107e20f419682c707aa0bbc174909519f900d605b884b108a0ddc401400180160d4404080dd018e)) (q (ReplayFast.packedGroup 6 0x641e188870ab609548438856805302dc01e8029002e0e2400c8833102220e47d688370c122bb482b8171214900f605b8029002e0e2400c803d104a07ec448860915da05ec6b181eb0ff900f600c803d2012207a01ec59500320f0c804855b169a421c40a4037a012208a014c0292496000400c834d016e00641e18833106e10d43628e4f050a08f47b44029800200a4304921905363ebc2b0844e805300a492980b7002e0e2400c889111161ccc10f86c310ce162c90e887300860762014c0170052031c92980b7002e0e2400c83c307ce0c5401b872d00862154191889710c100de1e1838907ce0c5492980b7003240d41948037009214bc02c858b109900de0008019031500a605b8019078638c438886cd005221b4848885480530f0c1c483e7016e00647408321109d006602e8083003200a400789c1006e0ad44da4037807a00640148083001e27041118969006e26f403e805d07860e444d890910d921b048d88f83137e14542fe913b0edd01f601b8019005201f402e80010112003c0148019010600dc4de89c11c9a26dc4d982b5136a43344d84089803200a401b800f0676020c4e089bd00ba0f0c15a89b513620c742ac91ab1f91017600c8029001e26ec1e18037003200a400789bd072203741f386c90d82027c4d840378112020c00c8029001e27042fd859b006e0172044c083003200a400789bf13820884126929101b625a445a8919045a07ac31b40838bb601aa03ec00f137a26dc8e3896880d70064014800f0eda0d2201ec03d003200a404083c3001e1db4354817f136a26f44d890910d921efc45a40698646423201ec00f0052006412640378732129476040198032020c027920900d2006401e8083006e0e4401483c3001e01ac94880890dde27f403e8a1312fa24bc0bd81ed07ce085c12886c50cae198c34d81e1040605147bb408981060e440148151011204848ac4089801e471c4bc406b807a00a4007806b12fa4024511406b8032020c01b802902ea0f0c007806b13f2281c508892b063a1d42035c3910786003c2d283e70d8e37bc768897712f6243c108898680d3006401e8083006e15a40148081001e0cc40ba8231043625b40348e4d224615346d48cf1012a03f48e64069810200644b68029043608c400782cf00fa00f401b808f00d202242da802b00d5022601b8569003200a4007890f01ce261a035c3d5090a0b0c30c83e880d315a4891854d0c2236ea01ec019005202040ba896d007a1e7c00080810d52002404980ab00a2072c7ef403d82ea09bc1404037803200dc041804f241100de00c8029001e1c0401b803d00d2280c50f806d03f6402479b8681146a283c1188e4c80d3085c00c83990106013c014808107ca08c40ba80690abe1eac3008089037101a6137803e807b006401b8083005202041f283c3001e260c3b08977073225ec45290910d8a393c71889870abe4a443d5860101b6243c04480d515d60e1201bc029001e00dc034803d1406287c79b8a0e807b00f40358f370f0a4972035c78124b901a60008081003200a404c839900d202b488386da80d30ec41dc833924b900de0008029001e1c0400c808f01020f0c0338e550f1e1e445018a1f066a01ac0348099141e0c8c81c83bf05321b1436386c90d36393c34886871c6228d494882b5126a28641558f77053a06ec26682b9083e12742cb8015006e476a04cc029001e280c00c808102ea0cc449a821b12da039c07e8a3519d20ad40de4019815200a404086a90182003c4c082170f1a006404780990dae00a40078a010ad207948a285b500da28340158ee707aa03ea0a8c00f238e25ea054c0c10032020435483910ad200a41f283c3001e114c05481b103ca0cdc1cb8e2f1c1246240a883e70d921b040b986d682a3054494d41b1801e00a4054856908a60f0c090834b1d0205447af8d8e8243003c36386c91bde1b0476891b2813315a400782210132185c22980a91b61030604086a9018201bc014800f02421e340044121801e0f0c014801900020304033856900ea07940548453024206c4948800f04361c1469741b18ad218540568559051e14543c141218c2e086c6d840c18242000400c85690052020400780c10c2e0d440d883150cbe011c05880ab0bd60edc18741b1803215a40f280290c2e166c00780a908a64a441c8808107860f9c36486c10d0e070c28a81b1038a026c5a48057180107165fe83410542367a0e1c56d0ade0d9415e8f5e83630f542eb896d090e033461141739dca1ce20a8c3150cbe46f402382c7061e38143574121803215a40148615018300042b4800f08a63014054c0c114ee280204cc21709e5006604c8029001e00649488935010225b40904099813200642cd8172811302043548309240901762af83990b1238b41a3401980520f0c0078019145a28d42ca855b04aa421c5014019813200a41e1800f00320e6404080890692001c148909700ed00661cc85810a72006492e87850f2e1dfc1c4825500b90266014800f044202a404c80810052184c30b875b0b6249740408f2705fe024c055805102a20bba054c00f0592087c10b8399130a1e547614099813228b4501874708a610fc6d8409987322cec04083e5011235f40e2834701c21574656906f03ae35b2014c0290e82094c014c029010a020438a86a90a62) (ReplayFast.packedGroup 6 0x21640f9844106463f1a009c03d016e010c009805d00e2006481780c680e3006439d8b6480bb00a401b8019016e004c410872f007a218c0218591043e0174443885700d21b1433190091d0e223c12880d710150176361838f10ad004e021821f016e00dc01e801900ba01c4014807500020e5c3a4801907860a2c7888e07002618140ab83ad1a4208f413a8515056202ec05040718002114c00984fb03e635da02ec00100520064431839700ea1d2442b8e0700d2348436385151e95010e00c80b7006e20d401e882b008620a404f86f4808720a47b98012806f00a400c803724c6088c3018083008602dc41b8823101a43fc5768e2d01c647fc3fd4043806e017401492630c06154c05b90f90a2a02a43cf804280bb00dc301802924c6088c0418395007a006405b882b0e3643fc57680431c5a117c41980e308e636446ba81d7197100de00c8037157e00dc01e805d02f201c204fc6cd00d101c600c83c3016e20ac41c88331022163c239822d15ee16b201bc0b700e200640148581006d01c605b803d02f2017400c8071013e4024445409f843e006480488670d860e3c42d40718032205c40f8517104901762c080288087052c87c403d816e010c014803d072200641e18837105201744198331013e2044116851f02da15640f688391fca402c302831d08da0dcc416405d803200a4414839707220f0c740843b06521b2436086871bc201d48d88810808702dc014803d0ad231541e880190786010c42c805d013e208c01b860501ae07b40bd880d047e033a02ec859072e0f44444805d08760ca436485770d821a1c6f0807503da208a021c03d00861cec00c80290ad2315404f80c7072e0f4481880c1104a181406b87ff019e01c41af82050df9033e2b4854f07de0fd41af80db08a211043a940c18032164410f839707220f441e18e3104aa1c2c05d901d1c8e145418e85ad1cd22064236807101a5010e01e80290b22087c2b48c5500320f0c06080c70e760e5c1c8856907a2207c6fa90311d020ca43b186c90d96145434386e324e639a414b80710572010c1558818818f1cec40a40c1800201d4488807f09f6114c2c5824480870b1c19680d300863c5c187403d8052006401e80c1018e2c5405b8029018200f400c80c718aa035c0f78605111a202c10f8591026e20841d987f8818f181493190f921fe186415140c1807a00640608b15003248b405b80190786250c44340c18052498c301822321fe38b401486dd089d02a6047823d00320f0c10f86bd1cfa494438186cd1d02086440a403d803200f40bc8b6b007a05e400c8b15005200f40bc8019016e027c8048820813f0e5c000835500ea03343a44099825a34b201ec01901322dac04c80b7003200f441a4099813202dc00c83c3111620e444882c52389026605b80190786026441b850b1065026604c802904661b7400c900907a2068438c80f903b9026674980288107099c166405d91123a0442c404d8a3a026201ac399006900a600b8029009a02dc1c48019010a20dc02e881100da149c7eb8def0dda020c8d88834810702140bc405d80320174041883880bb0064042883707123eb4408800100ba20d428e8285047a0266351809b0175017600c8085106e0e247d682591021013605b8029010a017402680170712006404f8099238e208a04cc0190712027c0fd90310131027e41081fb1119017605b8029250200a402e80838c0a04da02ec04d0052000400b8019050a08f402e888d11223d0c38686c106be3dcc42c405d803200041428275047a0e241e1821f0b220174447851d0ab21d8c1af844110b5017600c83c31c62244c38886cd10ae424407f886e809b02dc014801700ba183400c80830f5612ac87c8619009a021439a40838032020c042803681070e240fd81f1220900de01b889080bb0964014c0170106017401480b7003220448e38834805300a402e82230c06022625c8f6f21fd01760418029002e02dc044801910660f0c41b805d106a14742ac8708810702dc0148083002e0e2400c80a9103e07ec44485ff238e221c25c809f21fd02a60418029015203042ff80170032031c03685ff226e471c0bd880b02ce135a063c1f10515030600b801906b60304446882300da1e1c3fd40c1871200641e181fb1cfa1c0c36685e8815300a40418603097243fc014809f84463dba041c029002e020c05b805d0032221c04485590032222404ccbb903e60d7a041c0b7000200a404180958bfe0a2a041c0830052025400c888d0002086c0ab8267101a059c04c81f30ff5026611d8d7c812b005c1c480950b22087c1c480190c7e1bfc1af84fb0d823b9204ac21f0d86164400c88630b26033c37c886f0cc6478c3f0880a811317fc09b4083805201763018136806b074409e4029816e00d401480191072006400b83c3106a155c41988291d0210ec19486c50d921a6c727868709121e64416882b065a1fa422981711a8100d60148017006a02dc00c805d0106471c412408380ba006404191c7103d020e02e85570b2a00641e1808304aa421a041d1c7102901f614480af0465017600c803d111d00d605b802900320174447888b0032216c2ac8019078600d40f987fc80bb00a400b838900320f0c01e859500020a1411e8e310e1a1b0402e88551ee61fda02ec557210e47043f6403d8b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x20c1dd406f800a012c00081570516181400180cd08220fac1f68417020e014457280ff0e2a02148bc840108363804690823d09a201bc2c583d7237e020e58e8017000200a43d38125010501be6908017000201bc01483c9010608bc5f38543092d020e00b89e901062a8c529809114f9041e0028275020e48ec08e84cf21b50496117851d161e2cc455e80bf15cd036611781c4810f0fac070404b8192012c14582850007000c1418fdf16aa118c27c800b8b3e042a001c0050c1a0a0c0428057024a000c19e807f0dae002c332810b08ca4762005c0510c1a0a0c10484ef09ea382c61180e903c613c406c80f501ee38840709189186630ec5da831107d60fd43f78087056e0bec005818508862622092c0050012162c00f866509ea10c42404119816e044e0c680d0820b003c41e40fb8cbe27fc50a831f1449037600790bc81af0e642c340218eaa035c06e81ad0356377407d8021179103ee6ee8bdd17c206ac7e78bc681970dbc1bd8584815f003c4ff404b810a08ca010c113168d00760f8804b0042007407d800104660aec05781890da214442e783d30382061c63481ad04ad012e010801d1c1a0fe415d82368043000400e88b901f6245a00ec0fb0096245c02580fb0002306412b90ed032a064c6348187038200c4119801d004216dc1008ac915ba0454566404b80fa012c07d82830466172c2db80cb024a0414729876b02762f52082c0cb1bfe394c5578119020904966ff8acb159a0674082c3bb004e48cc13281048197394c09281410266032c5bc41419a2e06446924125824a2c0209dc1930e89046656589011559012e72980fb0c4a1bdc16e804b172a067c5a940fb8002123c05785b90b9a172405180fb08c642048be8dff0dd212343378af11bf62aea07dc48f023217240578ff3014616e400080fb0146110c057800101ba1dbc0e0411980023f3a07dcddd0369037638e876881af05f45c48c3c818703742904097875e406a027c00f12fe00644094037814644ac01b80c9010a114c0b64037812e013c051912b010a3f3c22980371c162d62027c097009e028c0148fcf066e0f4c3468ad71fbe16cc2dd91bf05ca048204bc0a32256013c0148097072e2d143324097a26e1c5402780a300520e5c5a28b5516320f4c00f829f0062035c00f83970216025c1f980c3039d035e8e984bb0215013e007897f009e028c04a40918b2a0242027c023043625ba005c0cd048d001e92e8005809e02dc005800507a60a449398515009e0f0c00c81d9060a001c06b87330e5a487c38f40d18452008a027c00b000a0f4c0ec83050eea086c1a88022800f001406b808500b60a4c02782951f163aa42988005010a04ea002c00b01f6315400283fb07e2124483487d50f5a08bc23c802d04662e7a002c007000a034400c80b72229034600580fb01a2315483440d18016013c148829507f60fc406883d10379034600c822f07f60fc4248811901a2000405b81410e41046600c822f0782035c1c88b55000202dc39087190ab207b480840d781f61f3c00c92288017035c005800f03ad035e00582ac80cb15ac6a9400b823200a43ea822f01f61f3c032801707fa0fc42a480070016000403b876701a23b440368e3717a60d3c37f81330b51002e005811900521f5411780fb0f9e01941fe83f10a920fec6dd86050f9a122c787400b823200a43ea822f01f61f3c00b838d00ca0fc401180d705ee019c066800a823303ec00781190f9e00a43c94119801e04643da81cb0233072402783fb000e0a4c00283f10666021408c41c980320ab2086c1c90219072e01486ba837706ec13e827f1af106ee698827b1a4904662469069023103ee07d906903760fec1f8848d000e001408cd0d9039503ee0ec81bb009e0fec00383f7065a14bc33480fb098e04641ea830482330764027832d0cd206ec1fd83f7000e14bc07d84c70c0604620ecc00f055a075e00c8b128377003c149804f1d521e7c29881bb114e1e5a0ddc00f0526013c75487170f3e14c4197829503ae1cac3c58263010a06ec3ea807b0b1e02343c441d7801e0a4c0278ea90f3e14c44538b1283a30e3c81941cd826230fa0e5c3f1023a245c00080d083931b4c8ea8b8a838b00a401141c38446158a0ded1e705d60cac24541a5834a084c667811f1aa906ee2ad87d68373311c0ff41b7878244e20bcc17902fd06c6095811519d633c42b58cda834b084c088812b1a15068e0078a0a8343211405b8a24831f25fc10b89b88317062c6a08d4909aa352a0c5c18b09be13646a8418b85d2350a0bfcdcd09ba138c6eb417989b613946e941758032008a04bcdff003e382c04b9203163208020b9cd93020105b601b8c2321a62d620a8ca491cd5046e08d8d1c828b38040e4413d87a2104a09bd07f026e22f446b88e11c621c343438798826f07cc8e08ef70de6165434489cf0f322712090c3d124e503ee02483da81f302348d140e79c2a39fc0c240dd97de068c0d2818f1795035e01487d681a7061470a850f0b09033e26f8d2e818f0584704819a81830f3c036852724f502a60ea80610399028604f82848027004c1c3409f84160902041c029110501d610b802280e30f240db405d845a008a021c02911f500f68e388ac806f263c45889ad087e2642009c0370032004c05b888d007a21941e185590ff6) (ReplayFast.packedGroup 6 0x3ae0758d788237394c332403781d200dc62e83311b4e134408d8131005e014469886651786057c7158e0d21a605346d98457194e03940a3413181d200dc5aa411b81d200dc62e8d310006179c078811a806f03a485b8dad000600dc1988da70192380409b8da1005e0adc004851900b6494c098419381d236da0b3c0e901fa059c660915b1a610646074868c82c719dc382893302c623320acc0e902b1063e0748b54831b03a408e4121824201da0c5c20f1bda40d20bcc179114a07cc4c141898cea003c00c8a2b04aa05ba08fce0d16a9033e662811f1a59021e04384e3019d021e6d284e11a5900966988dad09b636ca00ec01d031206c40128086831334cc09581111a11061e6bc80f71b59060e26f84e51a61043e0878500830317ac8628cae820f0c9c083417f8262016c28c417d8cca416c5aa4173802a00ea091c0190865046600c86fa8227003c08940dd823205cc06e4119801e232a042c085023204ac0918c6482f307a40f581ed119d05ce00c88ca8187030c5f741619cf21622097c161061604a40978aca82db119422e866482d313dc840416186162acc0918aac80c30564054806102c205120abc15708c2106424685b305c105660ea819b0289055e2e082e7091d05561348bae82a313dc5aa414b803225fa0a2c003009d00162b183b50c0212c41978f8b073e17bc0024141801e4322056c003015904ee07682a6810705140b44065827e11aa00bc50d002d0016002808280c70cf403140018002019209bce0120ca0bb2099c00f045e08a44c24131801e280a02ec18d00b904960928acb15b604ac56a4125824a048c0988b16824b2ccc0938b0e8233350c0988c34822f2ea40958b808227289c085855081ff08a410d80fe821304248df410f82aa0162085c019144d04261e981c0820f0c944ff4105803202dc08240fb801e03ea01fc4b3007d03fe007896881f308948e540ef801e26e410f8a2881bf000c06f40e9800608c2070c18b02f213840bf406b801e01ac0c7802281570f5470080cd038e025c89840378662038401b802f00b100de19880e1006e02ac8328e010a810386832833101c225ac85b869e81c30cc40238045019a42dc1f583ed02b1037e00780191451036608280b70345034e5148019218d032e001800f034201ac04f40c78006031629e80b70147003c05080031089028600c809f800614f2048d18d0011003600680910222043c56a4091961e045c565408982562eb2043cd790ad636b200ec01d010e047c69985d91a39021e6668cbf0ad6331a042cda718b2049c6964005800a069a041c005207501f6002818280e700140a54067800a01ca032c00505190136002858a808700140d7403f800a1f1201ec005192900de0028f32806b00140d44029800a3c9a013c0051cbd005e00283fe80130014004401383ee38c2001c04d002e000c00980290792009c47c8335006a1c5489b80a10fea23fc04f823d07be023403d855b225622f40218f430b2a0e34385870d0e221acc358863305820aa407c82fd11ce0be41968136806b00140098003009a00a444d8065006a009c01b823d04ba00fc3fa4037802e010c01e800111f241fc22988d71136059c0338ed711fe17fc6024035800a009c3048035006e044c2cd808880cf019c46b88f91136059c00b83c90086114c01e907f0ab23b5c000878311fe14542ff927506da41bc94d40658052004c0268003004e23e444d816711ae019418f88e707c201f447f85ff117a05cc8a4407d8006009c04140298052013600280130006009c1a880372412013408981190e7e4292026d13708e201343fa88bd1136085447d404da26e013405b87e4809b411c11e84710bfe4294114817b016e1fdc3fc816703da06e2009c2d7000a01f401380030026077c904804d010700a447c8377117901f600182330aca0a12026c02911fd009e013808500060134142815722aa082c06c8175215501360138085002e000c11e8233051644143028043005223f402688fe804f00140429209004d019646b88e1064a23e2013c003002500960888d02803b35240328d248017054c0844003803a0a2c1428003019a0fb420b8411004a01f40058e0d0106009c0438cc7023e34ba043c087023e31fc077823a810f32fc0778c70804f34940138d488107020c075854301da04ac6c64083810632d407b8c9a810704ac08a8c728017002c08e407d80ae190c03e80f701d62d8c0968cb480fb01bc0778c7f190e04d45b0406f9a9234bc09a8b8280970014327402781de321a012c0030043021c0664003803a0a1400180210cca2d5400f810b07da0fcc012844f01d100960a680de8043000c0108a4901c205440744021803a0a2c2dd8021018e00da010c01d051616ec8958003048e0fd42a58480803b000c0e3807d050608cc01285c9009600741ea85b9014603140c08027090e000401083f501c203a4226839901a6081a010c005004206142c582e100be110a025c0cb08a6078a013d15b158a4142012c1c700060074119807d050600940138d9321860402013c14d0d31009611980a3018a01f414181c70365000e025800102ae0a2c00180cd07d60384025800102ae0a2c3028003019a10441f583ed082e041c07f8715010a45e4200841b1c02348411e84d115ca01bc08e85471bfe042c01283d7004e)) (q (ReplayFast.packedGroup 6 0x1ec7c4855b0ca5008600181128003003c06e80430002018c06f8021078202b4050844103e6040c18e832300be1f9c0dc40ad8376010a010c043004206ec0504021800602b400080ef01be0f3c2c88063072603742208ee50dda391c2d6846d03e60e9450d85590ec614540738ebb1a420ec41e88e0700422cda073c0030002037c06e8043015a018c03f801502f20284220851f050d02be00182708143000c007810a8087003c02192910191010e00080df014211d409c8043015a059c05040438002037c10e80ac806f494c00440018006003c94880c9015a00dc00085fb0216156403183930086028421d80dd0246114c0f9816b1dca060437586f30dea195c34486e30d9a05740f3856702f60d9c02f807f06b20d440dc81d1049e286a000c0030086166c0568063000211c41e98235030e01fc07380af041a05ec0d940af80060284085817b087635c2000c0af001e000c0218569030e166c05683e300c6028421d80ed035603fc00080c9020203f468341ab800606ac6e5819f803210520c3c59b033e112a057c003008602b4007810b01423b1406483a7236d010e00c8003015a06b42fe80430356003c20a821b030d017e001805e815b000c00c816e80c7003c03140938052024c0564063800602bc03185a2815f000c05740dd801e03720ddc2270029037600180dc82c30b3c14c81ab030d032600180191261018e00180628187063c706801080ef032407440739cf2063a00ac3990c02157c1f1814503861eac25584a71ee216140398585002a073c0b08077018506e60018019034504ce00181328333000c8de8327065214aa07dc00301f5057e001805a81f3000c07c4027804e47ea09ac2d3026a04b40bf40e980ca029205cc3ed0331029607480a50172057a052c0a505bd03a605f80a51aa9021e0748086823f03a408f40cf81d2033a030c0e900c104be074812e824b03a4092416d81d205b20a8c0e902a10036074800c803b03a400e408581d202120dac0e905b501be074806e834b03a40d2416581d20592073c0e901cd06ce07481fe836303a412d410d81d204320d7c0e906f9010e0748042835b03a472640c381d2030a0d5c0e920f106a60748ab4834f03a456b41a181d233fa0cfc0e91f5d06760748b9c833703a4652419781d2316a0cac0e91941064e0748b98830f03a46d1418381d2339a0bfc0e91a5505f60748d9c82ef03a42eb417381d217420b1c0e90ba9057e0748c6082af03a4625415381d22c820a7c0e9165d05360748b38829703a46d2414781d234ba0a1c0e91aed04fe0748c7e827703a4617413781d234b2098c0e91925049e0748ce4824303a4674411d81d233aa08dc0e91a39045e0748ba0822303a46d540ed81d236c2075c0e91af903960748dba817f03a469a40258252009205cc1270015026605c80e9017e02645cd40bf826a045a05cc00b1a8604a45d440a582560732031c01913fd017e00780191429013e0748011032216cc2dd804f03b63f7c00682e1009a076c02f806303a5028e16391a8809f03a402780a3014a032a051c0e903223f7c074866501d213440a284870b7616cc1728ad7001a028c0ab40a5890a199204ac0e91fbd013e074809501d2166c7ef8665001a06442dd804f01d20b941f182e10147028c090819a814703a4031805f032d01fe007814a80cb03a4168404b8076012c15b8d4f0222341a025cd3f022233ea01dcd470222340201bc0190a6609440b74025825a002a010c0e900a22d5200bc0e9098500460748664801703a40088d310016000c0b1401181d2005c008802116aa36cc69884dd00ae369a010c0e9002e31740088db31a6200845e1800b004a36b407980371b4e0bec47491cf11b2238c191809e806f03a402b8b54804b009400580030a7d0096074801718ba34c407290cb194d005e0748d31002e329c07580e9002200940748021178600446d990b50c7219246988143037605da00bc0e91a62002c00b811d029a365c01b803b000609e4466403b81d20044012d0b7004900de0748d31001610dc0c3401781d234c485b8dad017e03a400890b7004a36b4074800b00ae369c46c8e01056e3682008c0e900222cac653401181d2004485b817c802b103400b401181d236b4008811d00ae03a469880211786002c00a401181d234c40108bc31b5a002c0088057002b369c09d84e5006e027a008c0e91a6200845e1814f0c76188409f801100162e7c00a806500760bd40528d9702a6132c2f58db68043015407480210006369c698800b018a13740c18db31b5a109c207844e804303a46d380a3030636b469884dd1b6636840c9800300162ccc59a830901f6011c010857f0af60e140dd807f020e012c8de8a0a804300840bf40a38016031a01bc0b901450086074800b056e114c6d6400b81d2002c01b805700422d5201bc0e901da140401b90b716a900de0768501006e03a485b811a81db2cac00540bf81ee35e2005c0e9006e134465380bf1b423b246d68d3101da140409880511786192c70082790cca002c6cb413181d202fc6d08e0116a903b607480571c0e2d5205fc0e9194e04c40748dad1a6202fc5e1805100aa043c08e40bf81d203b4202842309a2004409f814f0c9602fc31d863d04ee188435f8445056e369c02b8b9f00b605ca098c0e9006e42dc3328e5316a9) (ReplayFast.packedGroup 6 0x16c12e84d10272126405b800d01da07e46e28dc30f86362a006c01d00ae007400680110576021c01d80c700ce00840af806300520364191814880230034008801f003a015c0554011804a0074006801b00221864217817700ae025a012c01d005e480c006801d0036058c0a28229002d003600e800d005e1ba40068487019a013a006c01d0062394c832801b034e00346ef85b3032100760158025216e037400e8063087e11040638067004100ae8328025825e06a40c78095003641442d981b4803b01bc01280890339006e1ea802b003600d400e818d062a043c02c802d018d00761ea801b00c216f4729802b006a00ec0638067003900d685b80468037011c2e385c107aa006c086908100ce008485b80348037011c20b85c70b820f4c1ea841d00560eb4729801b00a6019c0108063062a42dc02581b080a70c540638f61061e0f12023c3d5075e0eac1d48047031e029400f85bd02120562023c5c100c900ee0318199064a0582016c3c5008e045c06c402b805a00ac029818f07a60f54016805300760ec402a841d00f204d459b80d880f302740054053805a00ac2e09065035d00ee016803b0b8204440948d46807700b40158098805b0f54016807900a6021c016807900a60f542e0803a80a70ec40298b3680f30f54016807900ae00ee0888e530075021e056808680f300b400785c100c60f547298011004600540af802100ce031c06e90b700f102b672980ad02560682016c0b907aa0f4c007818f083a02f401680c70186002c07c80cf803202a2061c477004502f65bf8ba70256064a016c06700420f4c00783d5005a057c08c40b987aa17042e38bab021a06bc0b4908100ce055401040ad819e0682054c00f01e902163168e4f0bc2177c24a836906c2029c23786b680ef003c05640678c0e019c29c807680cf181c0b980e90b8a160a028c05b02b9007e008818f003e015c02880bd0a0200240619253222d01460c7801100ae031c02880b901c101460c78011003e015c04280511ca6019c07380a50afa02a400440e7831e004402b8e530a82063c0088e53024a03dc07383d522c9019e84a82e301f6028c0338dfc81ef040405240f5816e0052073c0e7014903ce0af802081e308bc0a540bf801e041205ec011017305b408f4087801604dc08a8e530241018672981a4802f03c4043800b002e42dc700805700c6047408a822b017d005e04380f101ba004400f80310662005c00480610afa445c06140178022005c05e8500810f031c05c80f10016015c04340b981e202e485b80c281e3037402880f120ca031c02b8063041203cc205844f1c2e10ac2168c4f062203ea079c171023903c627a80f301e20372079d0650276051c06e80f5023503c627a80f109ea41940cb80f702ad03c606e80f101e6050a08ec137028e0adc0bf409188d2024208bc32500c503f60078106817f060c09082b7023a42dc27a801080db031c000806d035a057c00a406d815a00040af801500da1b2403186c11ee60372036c15f0782031c0319091020e12c48f18fa70282045c90780bf00da03f410d81268007000c0c4407f800601fa0b7c0030485036600180d88283000c0a04167800605ba0a4c003029101ae001806a81df000c07741618006068a0aec003037d052e001867a8267000c212412d800610ca091c003082904660018352822f000c12441138006232a085c0031415041e001883e820b000c50a41038006286a080c0030c2d03fe001897e81db000c30940e78006185206fc0031231034e0018842818b000c42040bf8006209a050c003109501c6001827280db000c1364069800628aa01ac155036204a436c401d803a0082016c003033d00560018023029200d44098015017e018c0348841005a03142fe80a1037d00b61e9839700c607443648323005a092c010402d805a0052034c06d1e6d00d601a806901b900d6001858100460524031832301a6031401a80be80d301c41a88069015901c60018063004211040118149064608e41a98071107e034c79b80c501360cbc0a58ec902f9034e001823906961b24343838900c60d4c06e843f057d01a600180210292008c03188eb00d102fe0318003015a05240118323071e11fa016c02d01b9016e00190b2805b000c2fd805b12ca000c0118607018a02fc2fd8189005902fe0018106805b000c0118607005a0312050d0090127000c37d816e805b156c031843f08ee00b4893917a80b7001c02d85fb012501ce00180191455016e00a80238006041450540158006051400a821702de000c0a28015042e046200ac003002a0b3c0a28023003202dc03981bf00c6016c0508021212e14dc7cb81728143074436486c10aae13a406e4073828a088c1678063071e074436486c100b61dbc23885151f06008202dc1610471008e001801500460004421805b004211c450d816100c500560018145015a08b403980a100460054010805b00020522050c00300e60514056822d079a006405b80a11096005401080bf03a2018a05fc0030a3e1b1c723901f104d028611683cd0b1e018c19181d102221b1c02b8e47022e02fc09685ac80e70514056822d00e60282056c00301a5028600180c5004605d405b81bf0cf6018c1c7818a80e7000c0628223026603740318107087e044407680571c5a07f403940438b1e))) (q (q (ReplayFast.packedGroup 5 0xd4401680ef0056042c00a855f095d00560638077011e00040078021020205341e5810501660052015c351000600041aa8e930042040403e801582be0522001c003029200541a880ed096e03ca001c00f00d2031c016806b00060d442c0807701de008428b80bb016a008a008c00f004a040c00080110b0200840af802b02910046007800101fe00a4010815f029200b4948801080530004033803f00ba01da012c00f003200941cb80b70189009600c80b704720034016801901520f440008077043e020c0128041005e016404a818f066204f4014402582ca005c07440018002003c06480248063063c0a88e6a805b003c00080df012600ae0408045012100a600691e8804b00040a0401f801a02ba00ec00d1491006e15984c0802b003c06880fe8023006403a807e800f391c2b84001801e0004008801b004201b4012855900020f0c00c8015000e057200dc01b004a000400c83c3002a06ec0ae855b000f3ffc0314001804a006c00a800f02920004034825f003e1c3436080dd005200840338007003900a67b98062800300940008148804b023400d800f016e005412e803900f6029c31a8713003e00a4034401f8942178a00dc011018d00560318015003e006c008800f004a034c04f8029837603ca012c015003e006c0088005801e031c05b80fd00da0014010401f8036003c028401b801e00040394015802a006a00ec07700ba01fa00ac0150ab600640ad8166802b00740a4838f001a097c2ad8149001e176c09c80710022032c03b81b7002a0c5416384ad01e2038c0ca80d501b900762ed813900e20044065800f016e00741c9838b0042040c033858100ee017407f401d801e098c046801f02160cac163801d00ee08bc0a78042803f0f34131808d07ba0cbc00e80770b1e021437c8fe6803b019c079401b817e017c05b80fc80230044007801b00e61b943858e47001e01cc006857100ed006e0008011803a02dc00e801109a204e40078133025a057c010801b0bf614ea00dc4d1003607e403b8139001e04b40998113003a018c01d843f09d61b7c37086570d2237bc7238ebd0042007c2c080db01fe08b4005819b22de39aa00fc063001e042c08181232212026c16a401b803a134409c815f004202dc0078113026604b406d800f001a01dc00d80ff045a07ac098401ba4a6013400d401d8272003406e816b01aa03c406d813e803704fc04e8b60802300440ae81490dca1c4436683c31d02018a008c13900e21344007808d00f60974008801b0dca1c4431980b7014e00cc01c80bf058e0cb418780630146462c3e1844f022604b421f8cae8037003c02d4011801e) (ReplayFast.packedGroup 4 0xdfc0138144800f0aac18f84d1000a05240af8021001e002c01180030716003403b80dd087e0af43418685221a37bc72380690182157c0a29253001200bc02c800701ae145473e802c800f42dc0c7801d00610016007800d00ee000c1e48019016e00140508011018e3a0400386c6802302dc00c800f0016008c0008fa90662041c02c831d003e004a002c00d00ee0064007800b0046000c00880c7000a06ec198831d0042016457c809b0027005c0884011801a01dc00183c91d021b1c723801323c1002e16780cf001a01dc0018001001e002c0a4815f00420044034803f018e0d14009c591005900460a4808d00060e2c006807707920cd4007858f068a031c2c785db07be05bc7248f890e160aac359810505820cbc021400b801a01dc000800f010202c4016826b002601a2001c00f004a040c008800d00060054063800b0056003c07f822300ee1b7401a91df045a0f3c000802d1c12023c2c8817b03ea16fc11e8ac2806b0f3c0008515007a00b42df808f08b500ae00a800f01fe01dc1168021020207b4075400b801e03fc03b822d03f2002c01580210202409c28f80e48057003c07f8077045a07e400591630216031c2af802d001e03fc11682230002023c0bd85911962061437c81530cc60f2c6f48105047a3e6a00ac003001e)) (q (ReplayFast.packedGroup 3 0xcc0208049000e00840048105006e051406086a500521a841d180c70d360d72004c00700420004002804900820114006807700060f2400780b7020e42443638def018200dc0a240078002001402480450066003403b80030792003c0af8149020e424436286c70d3637bc72386551c250016001800d00ee0f24000800f000a001c04080b1166e00b4077823d04d6022c0348e3112261c2c01086231d3a391c72a866d0d6a4792003c00f000a002c011814902be008400380c700520cc402c8145005e00da003c0050292057c010800f0016008c0068077000213440038105058e0cb400d8f45239e0c3402e80ed0976) (ReplayFast.packedGroup 0 0x18c001838b001a01dc000800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27092 : (runProg 6 (evenMask 217) (s27092,get4 s27092 0) p27092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h64 h68 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27092 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5224 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1477,(R Z5757 u100 100),Z1477,Z1477⟩,⟨Z2522,Z7278,Z2522,Z2522⟩,Z3295⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5304 u112 112),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R Z1647 u64 64),Z5850,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2771,(R Z7504 u88 88),Z2771,Z2771⟩,Z3639⟩,⟨⟨(R u22 Z1051 22),(R Z5412 u84 84),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2017,Z6430,Z2017,Z2017⟩,⟨(R Z2889 u88 88),(R Z7622 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3877⟩,⟨⟨Z1279,Z5613,Z1279,Z1279⟩,⟨(R u107 Z2239 107),(R Z6976 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3099,(R Z7744 u92 92),Z3099,Z3099⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5244,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u14 Z1531 14),Z5777,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u49 Z2578 49),Z7417,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3388⟩,⟨⟨Z724,(R Z5339 u84 84),Z724,Z724⟩,⟨(R (R Z1779 u66 66) u100 100),(R Z5867 u112 112),(R (R Z1779 u66 66) u100 100),(R (R Z1779 u66 66) u100 100)⟩,⟨Z2807,Z7531,Z2807,Z2807⟩,Z3707⟩,⟨⟨(R u22 Z1105 22),(R (R Z5537 u93 93) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2057,Z6497,Z2057,Z2057⟩,⟨Z2960,(R (R Z7646 u88 88) u92 92),Z2960,Z2960⟩,Z4224⟩,⟨⟨Z1317,Z5640,Z1317,Z1317⟩,⟨(R u45 Z2307 45),(R Z7008 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3143 109),Z7778,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4608 u100 100)⟩⟩,⟨⟨⟨(R u72 Z329 72),Z5271,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1574,(R Z5796 u100 100),Z1574,Z1574⟩,⟨Z2648,(R Z7434 u92 92),Z2648,Z2648⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5370 u84 84) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z6176,Z1890,Z1890⟩,⟨Z2832,(R Z7569 u88 88),Z2832,Z2832⟩,Z3741⟩,⟨⟨Z1155,(R Z5556 u100 100),Z1155,Z1155⟩,⟨Z2175,Z6657,Z2175,Z2175⟩,⟨Z2989,(R Z7673 u88 88),Z2989,Z2989⟩,(R (R Z4295 u84 84) u112 112)⟩,⟨⟨Z1343,(R Z5716 u93 93),Z1343,Z1343⟩,⟨(R u45 Z2332 45),Z7119,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,Z7813,Z3198,Z3198⟩,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5288,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1591 27),Z5819,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2713 113),(R Z7460 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3585⟩,⟨⟨(R (R (R (R Z986 u67 67) u81 81) u84 84) u91 91),(R (R Z5392 u84 84) u112 112),(R (R (R (R Z986 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z986 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z1979,Z6350,Z1979,Z1979⟩,⟨Z2853,(R Z7593 u92 92),Z2853,Z2853⟩,Z3827⟩,⟨⟨(R Z1199 u88 88),Z5581,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u43 Z2217 43),(R Z6947 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3033 107),(R Z7695 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z4432⟩,⟨⟨(R u27 Z1381 27),(R Z5741 u93 93),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7225,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64),Z4728⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5231,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1490,Z5762,Z1490,Z1490⟩,⟨(R u49 Z2532 49),(R Z7292 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3303⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z5308,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5855 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2781,(R (R Z7511 u64 64) u88 88),Z2781,Z2781⟩,Z3656⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R Z5416 u84 84),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z2041,(R (R Z6453 u88 88) u92 92),Z2041,Z2041⟩,⟨(R u49 Z2902 49),Z7628,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3881⟩,⟨⟨(R (R Z1305 u81 81) u93 93),(R Z5618 u100 100),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u43 Z2243 43),(R Z6980 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3103 u92 92),(R Z7754 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩,(R Z4571 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5259 u93 93) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 (R u14 Z1536 14) 22),(R Z5781 u112 112),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨(R u113 Z2603 113),(R Z7422 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩,⟨⟨Z764,(R Z5345 u84 84),Z764,Z764⟩,⟨Z1784,Z5871,Z1784,Z1784⟩,⟨Z2817,Z7536,Z2817,Z2817⟩,Z3713⟩,⟨⟨(R u22 Z1109 22),(R Z5542 u100 100),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2066,(R Z6540 u92 92),Z2066,Z2066⟩,⟨Z2970,(R (R (R Z7651 u64 64) u88 88) u92 92),Z2970,Z2970⟩,(R Z4235 u112 112)⟩,⟨⟨Z1321,(R Z5645 u112 112),Z1321,Z1321⟩,⟨(R u109 Z2313 109),Z7023,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),Z7785,(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4624⟩⟩,⟨⟨⟨(R u72 Z336 72),Z5275,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1578 27),(R Z5803 u100 100),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2665,(R Z7443 u64 64),Z2665,Z2665⟩,Z3545⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u84 84) u86 86),(R Z5376 u84 84),(R (R (R (R Z930 u66 66) u81 81) u84 84) u86 86),(R (R (R (R Z930 u66 66) u81 81) u84 84) u86 86)⟩,⟨(R u109 Z1924 109),Z6300,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2836,(R Z7574 u88 88),Z2836,Z2836⟩,Z3760⟩,⟨⟨Z1170,Z5569,Z1170,Z1170⟩,⟨Z2180,Z6912,Z2180,Z2180⟩,⟨Z2993,(R Z7678 u88 88),Z2993,Z2993⟩,(R Z4312 u84 84)⟩,⟨⟨Z1353,(R (R Z5723 u93 93) u100 100),Z1353,Z1353⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7190 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3202,Z7819,Z3202,Z3202⟩,Z4692⟩⟩,⟨⟨⟨(R u14 Z466 14),Z5292,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1608,Z5826,Z1608,Z1608⟩,⟨(R u113 Z2726 113),Z7484,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3594⟩,⟨⟨Z993,(R Z5399 u84 84),Z993,Z993⟩,⟨Z1990,Z6384,Z1990,Z1990⟩,⟨(R Z2865 u64 64),Z7599,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3854⟩,⟨⟨Z1206,(R Z5598 u93 93),Z1206,Z1206⟩,⟨(R u43 Z2224 43),Z6960,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,Z7702,Z3052,Z3052⟩,Z4456⟩,⟨⟨(R u27 Z1414 27),(R (R Z5745 u93 93) u112 112),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u49 Z2505 49),(R Z7234 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3241,(R (R Z5197 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5236 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u14 Z1522 14),Z5767,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u113 Z2552 113),Z7405,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u45 Z634 45),Z5312,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5859,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2785 u86 86),Z7516,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3672⟩,⟨⟨(R u22 Z1097 22),(R Z5512 u100 100),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2047,(R Z6460 u88 88),Z2047,Z2047⟩,⟨(R u113 Z2937 113),(R (R Z7633 u88 88) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3885⟩,⟨⟨Z1309,(R Z5622 u100 100),Z1309,Z1309⟩,⟨(R u43 Z2248 43),(R Z6993 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3115 45),(R (R Z7765 u64 64) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩,Z4579⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R (R Z5263 u93 93) u112 112),(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z1558,Z5785,Z1558,Z1558⟩,⟨(R u113 Z2614 113),(R Z7426 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩,⟨⟨(R Z775 u80 80),(R Z5349 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1802 43),Z6050,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2821,Z7552,Z2821,Z2821⟩,Z3719⟩,⟨⟨(R u22 Z1113 22),(R Z5546 u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u72 Z2091 72),Z6582,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2978,(R Z7656 u88 88),Z2978,Z2978⟩,Z4248⟩,⟨⟨Z1325,(R (R Z5708 u93 93) u100 100),Z1325,Z1325⟩,⟨(R u109 Z2317 109),Z7031,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3184 u64 64),(R Z7790 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩,Z4640⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5279 u100 100),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u27 Z1583 27),(R (R Z5807 u100 100) u112 112),(R u27 Z1583 27),(R u27 Z1583 27)⟩,⟨(R (R Z2678 u84 84) u100 100),(R Z7448 u92 92),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3566⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u86 86),(R Z5381 u84 84),(R (R (R Z934 u66 66) u81 81) u86 86),(R (R (R Z934 u66 66) u81 81) u86 86)⟩,⟨Z1953,(R Z6310 u92 92),Z1953,Z1953⟩,⟨Z2840,(R Z7578 u92 92),Z2840,Z2840⟩,Z3769⟩,⟨⟨Z1188,Z5573,Z1188,Z1188⟩,⟨Z2204,Z6935,Z2204,Z2204⟩,⟨Z2997,(R Z7682 u88 88),Z2997,Z2997⟩,(R Z4388 u100 100)⟩,⟨⟨(R Z1357 u92 92),(R Z5732 u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2360 109),Z7198,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3206,(R Z7836 u64 64),Z3206,Z3206⟩,(R Z4701 u112 112)⟩⟩,⟨⟨⟨(R u76 Z489 76),Z5296,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5830 u112 112),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨Z2745,(R Z7489 u88 88),Z2745,Z2745⟩,Z3614⟩,⟨⟨Z1000,(R Z5404 u84 84),Z1000,Z1000⟩,⟨Z1994,Z6406,Z1994,Z1994⟩,⟨Z2869,Z7603,Z2869,Z2869⟩,Z3861⟩,⟨⟨(R u22 Z1214 22),(R Z5605 u93 93),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2228 107),Z6967,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3075 u64 64),(R Z7726 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4528 u93 93)⟩,⟨⟨(R u27 Z1420 27),(R Z5749 u93 93),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u113 Z2509 113),Z7239,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3258,(R Z5201 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z5240,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1526,Z5771,Z1526,Z1526⟩,⟨(R u113 Z2556 113),Z7412,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3322⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5333 u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1742,(R Z5863 u112 112),Z1742,Z1742⟩,⟨Z2796,(R Z7526 u92 92),Z2796,Z2796⟩,Z3679⟩,⟨⟨(R u22 Z1101 22),(R Z5532 u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,(R Z6480 u88 88),Z2051,Z2051⟩,⟨Z2952,(R Z7641 u88 88),Z2952,Z2952⟩,Z4204⟩,⟨⟨Z1313,(R Z5633 u112 112),Z1313,Z1313⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7002,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u45 Z3125 45),Z7774,(R u45 Z3125 45),(R u45 Z3125 45)⟩,(R Z4592 u100 100)⟩⟩,⟨⟨⟨Z320,(R Z5267 u93 93),Z320,Z320⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5789 u100 100),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨Z2640,(R Z7430 u88 88),Z2640,Z2640⟩,Z3498⟩,⟨⟨(R u16 Z787 16),(R (R Z5366 u84 84) u93 93),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1858,Z6066,Z1858,Z1858⟩,⟨Z2828,(R Z7563 u64 64),Z2828,Z2828⟩,Z3733⟩,⟨⟨Z1148,Z5550,Z1148,Z1148⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6597 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2985,(R Z7663 u88 88),Z2985,Z2985⟩,(R Z4276 u84 84)⟩,⟨⟨Z1332,(R (R Z5712 u93 93) u112 112),Z1332,Z1332⟩,⟨(R u109 Z2327 109),(R Z7097 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3193,(R Z7795 u64 64),Z3193,Z3193⟩,Z4660⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5283 u100 100),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1587,(R Z5815 u100 100),Z1587,Z1587⟩,⟨(R u49 Z2688 49),Z7455,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3574⟩,⟨⟨Z959,(R (R Z5386 u84 84) u100 100),Z959,Z959⟩,⟨Z1966,Z6332,Z1966,Z1966⟩,⟨Z2846,(R Z7587 u64 64),Z2846,Z2846⟩,Z3821⟩,⟨⟨Z1194,(R Z5577 u112 112),Z1194,Z1194⟩,⟨(R u43 Z2212 43),Z6941,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7688 u92 92),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩,Z4412⟩,⟨⟨(R u27 Z1363 27),(R Z5737 u93 93),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7206,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3210,(R Z7847 u64 64),Z3210,Z3210⟩,Z4712⟩⟩,⟨⟨⟨Z512,Z5300,Z512,Z512⟩,⟨(R u16 Z1633 16),Z5842,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u22 Z2754 22),(R Z7500 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3619⟩,⟨⟨(R Z1015 u4 4),(R (R Z5408 u84 84) u112 112),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2000,Z6416,Z2000,Z2000⟩,⟨Z2880,(R Z7611 u64 64),Z2880,Z2880⟩,Z3873⟩,⟨⟨Z1254,Z5609,Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R (R Z6972 u88 88) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3080,(R Z7737 u92 92),Z3080,Z3080⟩,(R Z4544 u93 93)⟩,⟨⟨Z1428,(R Z5753 u100 100),Z1428,Z1428⟩,⟨(R u113 Z2515 113),(R Z7255 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3263,(R Z5205 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5225,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1487,(R Z5758 u100 100),Z1487,Z1487⟩,⟨(R u49 Z2524 49),Z7279,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3297⟩,⟨⟨(R u107 Z551 107),(R Z5305 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1655,Z5851,Z1655,Z1655⟩,⟨Z2772,(R Z7506 u88 88),Z2772,Z2772⟩,Z3652⟩,⟨⟨Z1084,(R Z5413 u84 84),Z1084,Z1084⟩,⟨Z2018,Z6434,Z2018,Z2018⟩,⟨(R Z2890 u88 88),Z7623,(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z3878⟩,⟨⟨(R (R (R Z1301 u81 81) u91 91) u93 93),Z5614,(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨(R u107 Z2240 107),(R Z6977 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3100 u92 92),(R Z7745 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5245,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1532,Z5778,Z1532,Z1532⟩,⟨(R u49 Z2579 49),Z7418,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩,⟨⟨(R u16 Z729 16),(R (R Z5341 u84 84) u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1780 u66 66) u100 100),(R Z5868 u112 112),(R (R Z1780 u66 66) u100 100),(R (R Z1780 u66 66) u100 100)⟩,⟨Z2809,Z7532,Z2809,Z2809⟩,Z3708⟩,⟨⟨(R u22 Z1106 22),(R Z5539 u93 93),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2060,Z6511,Z2060,Z2060⟩,⟨Z2962,(R (R Z7647 u88 88) u92 92),Z2962,Z2962⟩,Z4228⟩,⟨⟨Z1318,Z5641,Z1318,Z1318⟩,⟨(R u45 Z2309 45),Z7009,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7781 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4612 u100 100)⟩⟩,⟨⟨⟨(R u72 Z330 72),(R Z5272 u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1575,(R (R Z5797 u100 100) u112 112),Z1575,Z1575⟩,⟨Z2650,Z7435,Z2650,Z2650⟩,Z3531⟩,⟨⟨Z883,(R (R Z5372 u84 84) u93 93),Z883,Z883⟩,⟨(R u45 Z1892 45),Z6182,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2833,(R Z7570 u88 88),Z2833,Z2833⟩,Z3756⟩,⟨⟨Z1158,(R Z5558 u100 100),Z1158,Z1158⟩,⟨Z2176,Z6694,Z2176,Z2176⟩,⟨Z2990,(R Z7674 u88 88),Z2990,Z2990⟩,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z1350,(R (R Z5719 u93 93) u100 100),Z1350,Z1350⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7141,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3199,(R Z7814 u64 64),Z3199,Z3199⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5289,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1592,(R Z5823 u112 112),Z1592,Z1592⟩,⟨(R u113 Z2714 113),Z7464,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3589⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R Z5393 u84 84),(R (R (R Z988 u67 67) u81 81) u91 91),(R (R (R Z988 u67 67) u81 81) u91 91)⟩,⟨Z1987,(R Z6356 u88 88),Z1987,Z1987⟩,⟨Z2856,(R (R Z7596 u64 64) u92 92),Z2856,Z2856⟩,Z3829⟩,⟨⟨(R u22 Z1202 22),Z5582,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u43 Z2218 43),Z6954,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3037 107),(R (R Z7696 u64 64) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4436 u100 100)⟩,⟨⟨(R u27 Z1382 27),(R Z5742 u93 93),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7227 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1519,(R Z5763 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2549 113),(R Z7399 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3305⟩,⟨⟨Z618,Z5309,Z618,Z618⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5856 u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R Z2782 u86 86),(R Z7512 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3658⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5417 u84 84),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z2043,(R (R Z6456 u88 88) u92 92),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R Z7629 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3882⟩,⟨⟨(R (R (R Z1306 u81 81) u91 91) u93 93),(R Z5619 u100 100),(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨(R u43 Z2244 43),(R (R Z6981 u64 64) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3104 u92 92),(R Z7755 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩,(R Z4572 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5260 u93 93),Z247,Z247⟩,⟨(R u22 Z1537 22),(R Z5782 u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u113 Z2604 113),(R Z7423 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3458⟩,⟨⟨(R Z772 u80 80),(R Z5346 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1789 43),Z5872,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2818,Z7537,Z2818,Z2818⟩,Z3715⟩,⟨⟨(R u22 Z1110 22),Z5543,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2078,(R Z6552 u92 92),Z2078,Z2078⟩,⟨Z2973,(R Z7653 u88 88),Z2973,Z2973⟩,(R Z4236 u112 112)⟩,⟨⟨Z1322,(R Z5646 u112 112),Z1322,Z1322⟩,⟨(R u109 Z2314 109),(R Z7026 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z7786 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4628⟩⟩,⟨⟨⟨Z340,Z5276,Z340,Z340⟩,⟨(R u27 Z1579 27),(R Z5804 u100 100),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2675 u100 100),(R Z7444 u92 92),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3559⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u86 86),(R (R Z5377 u84 84) u112 112),(R (R (R Z931 u81 81) u84 84) u86 86),(R (R (R Z931 u81 81) u84 84) u86 86)⟩,⟨(R u109 Z1930 109),(R Z6302 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2837,(R Z7575 u88 88),Z2837,Z2837⟩,Z3761⟩,⟨⟨Z1173,Z5570,Z1173,Z1173⟩,⟨Z2201,Z6915,Z2201,Z2201⟩,⟨Z2994,(R Z7679 u88 88),Z2994,Z2994⟩,Z4372⟩,⟨⟨(R Z1354 u92 92),(R (R Z5724 u93 93) u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2337 45),Z7191,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3203,(R Z7826 u64 64),Z3203,Z3203⟩,(R Z4693 u112 112)⟩⟩,⟨⟨⟨(R u14 Z477 14),(R Z5293 u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1618,Z5827,Z1618,Z1618⟩,⟨Z2731,(R Z7485 u64 64),Z2731,Z2731⟩,Z3595⟩,⟨⟨Z994,(R Z5400 u84 84),Z994,Z994⟩,⟨Z1991,(R Z6398 u64 64),Z1991,Z1991⟩,⟨(R Z2866 u64 64),Z7600,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3858⟩,⟨⟨Z1208,(R (R Z5599 u93 93) u100 100),Z1208,Z1208⟩,⟨(R u43 Z2225 43),(R Z6961 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,Z7703,Z3067,Z3067⟩,Z4468⟩,⟨⟨(R u27 Z1415 27),(R (R Z5746 u93 93) u112 112),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u113 Z2506 113),(R Z7236 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3246,(R Z5198 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5237,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1523,Z5768,Z1523,Z1523⟩,⟨(R u113 Z2553 113),Z7406,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u109 Z657 109),(R (R Z5329 u84 84) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5860,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2786 u86 86),(R Z7522 u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3674⟩,⟨⟨(R u22 Z1098 22),Z5514,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2048,(R Z6464 u88 88),Z2048,Z2048⟩,⟨Z2942,(R Z7634 u88 88),Z2942,Z2942⟩,Z3886⟩,⟨⟨Z1310,(R Z5623 u100 100),Z1310,Z1310⟩,⟨(R u43 Z2250 43),(R Z6997 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3119 45),(R (R Z7768 u64 64) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩,Z4580⟩⟩,⟨⟨⟨Z300,(R Z5264 u93 93),Z300,Z300⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5786,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2616 113),(R Z7427 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩,⟨⟨Z776,(R Z5351 u84 84),Z776,Z776⟩,⟨(R u107 Z1827 107),(R Z6054 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2822,(R Z7556 u64 64),Z2822,Z2822⟩,Z3721⟩,⟨⟨(R u22 Z1114 22),Z5547,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2096 u100 100) u112 112),Z6586,(R (R Z2096 u100 100) u112 112),(R (R Z2096 u100 100) u112 112)⟩,⟨Z2979,(R Z7658 u88 88),Z2979,Z2979⟩,Z4252⟩,⟨⟨Z1326,(R Z5709 u93 93),Z1326,Z1326⟩,⟨(R u109 Z2323 109),(R Z7036 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3186,Z7791,Z3186,Z3186⟩,Z4648⟩⟩,⟨⟨⟨(R u72 Z383 72),(R (R Z5280 u100 100) u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1584 27),(R (R Z5809 u100 100) u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R (R Z2679 u84 84) u100 100),(R Z7449 u92 92),(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,Z3569⟩,⟨⟨Z936,(R (R Z5383 u84 84) u100 100),Z936,Z936⟩,⟨Z1962,(R Z6312 u92 92),Z1962,Z1962⟩,⟨Z2841,Z7579,Z2841,Z2841⟩,Z3771⟩,⟨⟨Z1189,Z5574,Z1189,Z1189⟩,⟨Z2205,(R Z6936 u92 92),Z2205,Z2205⟩,⟨Z2998,(R Z7683 u88 88),Z2998,Z2998⟩,Z4396⟩,⟨⟨Z1358,(R (R Z5733 u93 93) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2361 109),Z7200,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3207,Z7837,Z3207,Z3207⟩,(R Z4703 u112 112)⟩⟩,⟨⟨⟨Z495,Z5297,Z495,Z495⟩,⟨(R Z1623 u91 91),(R Z5831 u112 112),(R Z1623 u91 91),(R Z1623 u91 91)⟩,⟨Z2748,Z7492,Z2748,Z2748⟩,Z3615⟩,⟨⟨Z1002,(R Z5405 u84 84),Z1002,Z1002⟩,⟨Z1995,(R Z6410 u92 92),Z1995,Z1995⟩,⟨Z2872,(R Z7604 u64 64),Z2872,Z2872⟩,Z3862⟩,⟨⟨(R u22 Z1216 22),(R Z5606 u93 93),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2229 107),Z6969,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3076,Z7728,Z3076,Z3076⟩,(R Z4532 u93 93)⟩,⟨⟨(R u27 Z1422 27),(R Z5750 u93 93),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u113 Z2511 113),Z7246,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3260,(R Z5202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5241,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 (R u14 Z1527 14) 22),(R Z5774 u112 112),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨(R u113 Z2557 113),(R Z7413 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3324⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R Z5335 u84 84) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1754,(R Z5864 u112 112),Z1754,Z1754⟩,⟨Z2797,(R Z7527 u92 92),Z2797,Z2797⟩,Z3680⟩,⟨⟨(R u22 Z1102 22),(R (R Z5533 u93 93) u100 100),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2052,(R Z6481 u88 88),Z2052,Z2052⟩,⟨Z2957,(R (R Z7642 u64 64) u88 88),Z2957,Z2957⟩,(R Z4212 u93 93)⟩,⟨⟨Z1314,Z5635,Z1314,Z1314⟩,⟨(R u45 Z2299 45),Z7003,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3134 109),(R Z7775 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R Z4596 u100 100)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5268 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5790 u100 100),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2645,(R Z7431 u88 88),Z2645,Z2645⟩,Z3505⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z5367 u84 84) u93 93),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1859 u4 4),Z6068,(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨Z2829,(R Z7565 u64 64),Z2829,Z2829⟩,Z3735⟩,⟨⟨Z1151,(R Z5552 u100 100),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6598 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,(R Z7664 u88 88),Z2986,Z2986⟩,(R (R Z4280 u84 84) u100 100)⟩,⟨⟨Z1333,(R Z5713 u93 93),Z1333,Z1333⟩,⟨(R u109 Z2328 109),Z7102,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,(R Z7796 u64 64),Z3195,Z3195⟩,Z4664⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5284 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1588,(R Z5816 u100 100),Z1588,Z1588⟩,⟨(R u49 Z2700 49),Z7456,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3575⟩,⟨⟨(R (R (R (R Z983 u67 67) u81 81) u84 84) u91 91),(R (R Z5387 u84 84) u100 100),(R (R (R (R Z983 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z983 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z1967,Z6334,Z1967,Z1967⟩,⟨Z2847,(R Z7588 u92 92),Z2847,Z2847⟩,Z3823⟩,⟨⟨(R Z1195 u88 88),(R Z5578 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u43 Z2213 43),Z6942,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7691 u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩,Z4416⟩,⟨⟨(R u27 Z1364 27),(R (R Z5738 u93 93) u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7215 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R Z7848 u64 64),Z3211,Z3211⟩,Z4716⟩⟩,⟨⟨⟨(R u43 (R u27 Z531 27) 43),Z5301,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u16 Z1637 16),(R Z5844 u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2762,(R Z7501 u88 88),Z2762,Z2762⟩,Z3620⟩,⟨⟨Z1042,(R (R Z5409 u84 84) u112 112),Z1042,Z1042⟩,⟨Z2006,Z6422,Z2006,Z2006⟩,⟨Z2883,(R Z7617 u64 64),Z2883,Z2883⟩,Z3874⟩,⟨⟨(R u27 Z1255 27),Z5610,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2236 107),(R Z6973 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3083,(R Z7739 u92 92),Z3083,Z3083⟩,(R Z4548 u93 93)⟩,⟨⟨Z1431,(R Z5754 u100 100),Z1431,Z1431⟩,⟨(R u113 Z2516 113),(R (R Z7256 u64 64) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3291,(R Z5206 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5229,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1488,(R Z5759 u100 100),Z1488,Z1488⟩,⟨(R u49 Z2525 49),(R Z7286 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3299⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z5306 u112 112),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5853 u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2774,(R Z7507 u88 88),Z2774,Z2774⟩,Z3653⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z5414 u84 84),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z2020,Z6442,Z2020,Z2020⟩,⟨(R Z2891 u88 88),Z7624,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3879⟩,⟨⟨(R (R (R Z1302 u81 81) u91 91) u93 93),Z5615,(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨(R u107 Z2241 107),(R Z6978 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3101 u92 92),(R Z7748 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 (R u14 Z1533 14) 22),(R Z5779 u112 112),(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨(R u49 Z2588 49),Z7419,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3454⟩,⟨⟨(R u16 Z732 16),(R Z5342 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1781 u66 66) u100 100),Z5869,(R (R Z1781 u66 66) u100 100),(R (R Z1781 u66 66) u100 100)⟩,⟨Z2810,Z7534,Z2810,Z2810⟩,Z3710⟩,⟨⟨(R u22 Z1107 22),(R Z5540 u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2061,Z6520,Z2061,Z2061⟩,⟨Z2963,(R (R Z7648 u88 88) u92 92),Z2963,Z2963⟩,Z4232⟩,⟨⟨Z1319,(R Z5643 u112 112),Z1319,Z1319⟩,⟨(R u45 Z2311 45),Z7012,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3153 u93 93),Z7782,(R Z3153 u93 93),(R Z3153 u93 93)⟩,(R Z4616 u100 100)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5273,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1576,(R Z5798 u100 100),Z1576,Z1576⟩,⟨Z2651,Z7440,Z2651,Z2651⟩,Z3533⟩,⟨⟨(R u22 Z894 22),(R (R Z5373 u84 84) u100 100),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1913,Z6296,Z1913,Z1913⟩,⟨Z2834,(R Z7572 u88 88),Z2834,Z2834⟩,Z3758⟩,⟨⟨Z1161,(R Z5561 u112 112),Z1161,Z1161⟩,⟨Z2177,(R Z6889 u88 88),Z2177,Z2177⟩,⟨Z2991,(R Z7675 u88 88),Z2991,Z2991⟩,(R Z4300 u84 84)⟩,⟨⟨Z1351,(R (R (R Z5720 u93 93) u100 100) u112 112),Z1351,Z1351⟩,⟨(R u45 Z2334 45),(R Z7171 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3200,(R Z7816 u64 64),Z3200,Z3200⟩,Z4684⟩⟩,⟨⟨⟨Z455,Z5290,Z455,Z455⟩,⟨Z1606,Z5824,Z1606,Z1606⟩,⟨(R u113 Z2720 113),Z7475,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3591⟩,⟨⟨Z990,(R Z5397 u84 84),Z990,Z990⟩,⟨Z1988,(R Z6364 u92 92),Z1988,Z1988⟩,⟨Z2859,Z7597,Z2859,Z2859⟩,Z3830⟩,⟨⟨(R u22 Z1203 22),Z5585,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u43 Z2222 43),Z6955,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),Z7697,(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z4444⟩,⟨⟨(R u27 Z1383 27),(R (R Z5743 u93 93) u112 112),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7228 u88 88) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237,(R Z5194 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5233,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1520,Z5764,Z1520,Z1520⟩,⟨(R u113 Z2550 113),(R Z7401 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3308⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5310,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5857,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2783 u86 86),Z7513,(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3665⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z5510 u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z2044,(R Z6457 u88 88),Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R Z7631 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3883⟩,⟨⟨Z1307,(R (R Z5620 u100 100) u112 112),Z1307,Z1307⟩,⟨(R u43 Z2245 43),Z6988,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R Z7759 u92 92),Z3105,Z3105⟩,Z4576⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),(R Z5261 u93 93),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u14 Z1538 14),Z5783,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2605 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩,⟨⟨(R Z773 u80 80),(R (R Z5347 u84 84) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u43 Z1792 43),Z6042,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2819,(R Z7538 u64 64),Z2819,Z2819⟩,Z3716⟩,⟨⟨(R u22 Z1111 22),Z5544,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u72 Z2079 72),(R Z6556 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2975,(R Z7654 u88 88),Z2975,Z2975⟩,Z4240⟩,⟨⟨Z1323,Z5647,Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z7027,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),Z7787,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4632 u112 112)⟩⟩,⟨⟨⟨Z346,(R Z5277 u100 100),Z346,Z346⟩,⟨Z1581,(R Z5805 u100 100),Z1581,Z1581⟩,⟨(R Z2676 u84 84),(R Z7445 u92 92),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3563⟩,⟨⟨(R (R (R (R Z932 u66 66) u81 81) u84 84) u86 86),(R Z5378 u84 84),(R (R (R (R Z932 u66 66) u81 81) u84 84) u86 86),(R (R (R (R Z932 u66 66) u81 81) u84 84) u86 86)⟩,⟨(R u109 Z1931 109),(R Z6304 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2838,(R Z7576 u88 88),Z2838,Z2838⟩,Z3762⟩,⟨⟨Z1185,Z5571,Z1185,Z1185⟩,⟨Z2202,Z6933,Z2202,Z2202⟩,⟨Z2995,(R Z7680 u88 88),Z2995,Z2995⟩,(R Z4380 u93 93)⟩,⟨⟨(R Z1355 u92 92),(R Z5726 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7192 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3204,Z7833,Z3204,Z3204⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u14 Z478 14),Z5294,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1619 u91 91) u93 93),(R Z5828 u112 112),(R (R Z1619 u91 91) u93 93),(R (R Z1619 u91 91) u93 93)⟩,⟨Z2734,(R Z7487 u64 64),Z2734,Z2734⟩,Z3596⟩,⟨⟨Z996,(R Z5401 u84 84),Z996,Z996⟩,⟨Z1992,(R Z6402 u88 88),Z1992,Z1992⟩,⟨Z2867,Z7601,Z2867,Z2867⟩,Z3859⟩,⟨⟨Z1210,(R Z5601 u93 93),Z1210,Z1210⟩,⟨(R u107 Z2226 107),Z6962,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R Z7704 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4516 u93 93)⟩,⟨⟨(R u27 Z1417 27),(R Z5747 u93 93),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u113 Z2507 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252,(R (R Z5199 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z5238 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1524 22),(R Z5769 u112 112),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u113 Z2554 113),(R Z7410 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u109 Z659 109),(R Z5330 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5861,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2787,(R Z7523 u92 92),Z2787,Z2787⟩,Z3675⟩,⟨⟨(R u22 Z1099 22),(R Z5516 u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2049,(R Z6476 u88 88),Z2049,Z2049⟩,⟨Z2946,(R Z7635 u88 88),Z2946,Z2946⟩,(R Z4192 u84 84)⟩,⟨⟨Z1311,Z5626,Z1311,Z1311⟩,⟨(R u107 Z2271 107),(R Z6999 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3121 45),Z7771,(R u45 Z3121 45),(R u45 Z3121 45)⟩,Z4584⟩⟩,⟨⟨⟨Z316,(R Z5265 u93 93),Z316,Z316⟩,⟨(R (R Z1568 u78 78) u93 93),Z5787,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2617 113),(R Z7428 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R Z5363 u84 84) u93 93),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R (R Z1833 u67 67) u100 100),(R Z6056 u88 88),(R (R Z1833 u67 67) u100 100),(R (R Z1833 u67 67) u100 100)⟩,⟨Z2823,Z7557,Z2823,Z2823⟩,Z3722⟩,⟨⟨(R u22 Z1115 22),Z5548,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6588,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2983,(R (R Z7659 u64 64) u88 88),Z2983,Z2983⟩,(R Z4264 u84 84)⟩,⟨⟨Z1327,(R Z5710 u93 93),Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z7070 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3188,Z7792,Z3188,Z3188⟩,Z4652⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R Z5281 u100 100),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u27 Z1585 27),(R (R Z5810 u100 100) u112 112),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R (R Z2680 u84 84) u100 100),(R Z7451 u92 92),(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,Z3570⟩,⟨⟨(R u27 Z941 27),(R (R Z5384 u84 84) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1964,Z6314,Z1964,Z1964⟩,⟨Z2843,Z7582,Z2843,Z2843⟩,Z3773⟩,⟨⟨Z1190,Z5575,Z1190,Z1190⟩,⟨Z2206,Z6937,Z2206,Z2206⟩,⟨Z2999,(R (R Z7684 u64 64) u88 88),Z2999,Z2999⟩,(R Z4404 u112 112)⟩,⟨⟨(R Z1359 u92 92),(R Z5735 u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2363 109),(R Z7201 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3208,(R Z7841 u64 64),Z3208,Z3208⟩,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u76 Z501 76),(R Z5298 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1624 u91 91) u93 93),(R Z5838 u112 112),(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨(R u22 Z2749 22),Z7493,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3616⟩,⟨⟨Z1004,(R Z5406 u84 84),Z1004,Z1004⟩,⟨Z1996,Z6413,Z1996,Z1996⟩,⟨Z2877,Z7607,Z2877,Z2877⟩,Z3863⟩,⟨⟨Z1219,(R Z5607 u93 93),Z1219,Z1219⟩,⟨(R u107 Z2230 107),(R Z6970 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3077 u64 64),(R Z7729 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4536 u93 93) u112 112)⟩,⟨⟨Z1424,(R Z5751 u93 93),Z1424,Z1424⟩,⟨(R u113 Z2512 113),(R Z7247 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3261,(R (R Z5203 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),(R Z5242 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1528 22),Z5775,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2558 113),Z7414,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3325⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z5336 u84 84),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1755,(R Z5865 u112 112),Z1755,Z1755⟩,⟨Z2803,(R Z7529 u92 92),Z2803,Z2803⟩,Z3683⟩,⟨⟨(R u22 Z1103 22),(R Z5535 u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2054,(R Z6486 u88 88),Z2054,Z2054⟩,⟨Z2958,(R (R Z7643 u88 88) u92 92),Z2958,Z2958⟩,Z4216⟩,⟨⟨Z1315,Z5636,Z1315,Z1315⟩,⟨(R u45 Z2300 45),Z7004,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3137 109),Z7776,(R u109 Z3137 109),(R u109 Z3137 109)⟩,(R Z4600 u100 100)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5269,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1572,(R (R Z5791 u100 100) u112 112),Z1572,Z1572⟩,⟨Z2646,(R Z7432 u88 88),Z2646,Z2646⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5368 u84 84) u93 93) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1862 u4 4),Z6134,(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨Z2830,(R Z7567 u88 88),Z2830,Z2830⟩,Z3737⟩,⟨⟨Z1152,(R Z5553 u100 100),Z1152,Z1152⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6612,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2987,(R Z7665 u88 88),Z2987,Z2987⟩,(R Z4292 u84 84)⟩,⟨⟨Z1338,(R Z5714 u93 93),Z1338,Z1338⟩,⟨(R u45 Z2330 45),(R Z7106 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3196,Z7799,Z3196,Z3196⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5286,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u27 Z1589 27),Z5817,(R u27 Z1589 27),(R u27 Z1589 27)⟩,⟨(R u113 Z2708 113),Z7457,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3577⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u91 91),(R (R Z5388 u84 84) u100 100),(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (R Z984 u81 81) u84 84) u91 91)⟩,⟨Z1968,Z6336,Z1968,Z1968⟩,⟨Z2850,(R Z7589 u92 92),Z2850,Z2850⟩,Z3825⟩,⟨⟨(R Z1197 u88 88),(R Z5579 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2214 43),Z6944,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),(R Z7693 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4420⟩,⟨⟨(R u27 Z1368 27),(R Z5739 u93 93),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7217 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3232 u64 64),Z4720⟩⟩,⟨⟨⟨(R u43 (R u27 Z532 27) 43),Z5302,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u16 Z1639 16),(R Z5845 u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2763,(R (R Z7502 u88 88) u92 92),Z2763,Z2763⟩,Z3635⟩,⟨⟨(R u22 Z1044 22),(R (R Z5410 u84 84) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2009,Z6425,Z2009,Z2009⟩,⟨Z2887,Z7618,Z2887,Z2887⟩,Z3875⟩,⟨⟨(R u27 Z1258 27),Z5611,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u107 Z2237 107),(R Z6974 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3089,(R (R Z7740 u64 64) u92 92),Z3089,Z3089⟩,(R Z4552 u93 93)⟩,⟨⟨(R Z1439 u12 12),(R Z5755 u100 100),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2518 113),Z7260,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3292,(R Z5207 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z5230 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1489,Z5761,Z1489,Z1489⟩,⟨(R u49 Z2528 49),Z7288,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3301⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z5307,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5854 u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2777,(R Z7508 u88 88),Z2777,Z2777⟩,Z3654⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z5415 u84 84),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z2021,(R Z6452 u88 88),Z2021,Z2021⟩,⟨(R Z2892 u88 88),(R Z7626 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3880⟩,⟨⟨(R (R Z1304 u81 81) u91 91),Z5616,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2242,(R Z6979 u88 88),Z2242,Z2242⟩,⟨(R Z3102 u92 92),(R (R Z7753 u64 64) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R Z4569 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5258 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u14 Z1535 14),(R Z5780 u112 112),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u113 Z2602 113),Z7421,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3455⟩,⟨⟨Z750,(R (R Z5343 u84 84) u100 100),Z750,Z750⟩,⟨(R Z1782 u66 66),Z5870,(R Z1782 u66 66),(R Z1782 u66 66)⟩,⟨Z2815,Z7535,Z2815,Z2815⟩,Z3712⟩,⟨⟨(R u22 Z1108 22),(R Z5541 u93 93),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2063,(R Z6538 u92 92),Z2063,Z2063⟩,⟨Z2965,(R (R Z7650 u88 88) u92 92),Z2965,Z2965⟩,(R Z4233 u112 112)⟩,⟨⟨Z1320,(R Z5644 u112 112),Z1320,Z1320⟩,⟨(R u45 Z2312 45),Z7018,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z7783,Z3158,Z3158⟩,(R Z4620 u100 100)⟩⟩,⟨⟨⟨(R u72 Z335 72),Z5274,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1577 27),(R (R Z5802 u100 100) u112 112),(R u27 Z1577 27),(R u27 Z1577 27)⟩,⟨Z2659,Z7442,Z2659,Z2659⟩,Z3540⟩,⟨⟨Z907,(R Z5375 u84 84),Z907,Z907⟩,⟨(R u109 Z1918 109),Z6298,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2835,(R Z7573 u88 88),Z2835,Z2835⟩,Z3759⟩,⟨⟨Z1167,(R Z5567 u112 112),Z1167,Z1167⟩,⟨Z2178,Z6902,Z2178,Z2178⟩,⟨Z2992,(R (R Z7677 u64 64) u88 88),Z2992,Z2992⟩,(R Z4304 u84 84)⟩,⟨⟨Z1352,(R (R Z5722 u93 93) u100 100),Z1352,Z1352⟩,⟨(R u45 Z2335 45),Z7189,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3201,Z7818,Z3201,Z3201⟩,Z4688⟩⟩,⟨⟨⟨Z459,Z5291,Z459,Z459⟩,⟨Z1607,Z5825,Z1607,Z1607⟩,⟨(R u113 Z2725 113),(R Z7482 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3593⟩,⟨⟨Z991,(R (R Z5398 u84 84) u112 112),Z991,Z991⟩,⟨Z1989,Z6366,Z1989,Z1989⟩,⟨(R Z2861 u64 64),Z7598,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3847⟩,⟨⟨(R u22 Z1205 22),Z5586,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u43 Z2223 43),(R Z6959 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u91 91),Z7701,(R Z3047 u91 91),(R Z3047 u91 91)⟩,(R Z4452 u112 112)⟩,⟨⟨(R u27 Z1385 27),(R (R Z5744 u93 93) u112 112),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R Z2456 u64 64),(R Z7229 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3239,(R Z5195 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5234,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1521 22),Z5765,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2551 113),Z7402,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5311,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5858,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2784 u86 86),Z7514,(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3671⟩,⟨⟨(R u22 Z1096 22),Z5511,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2046,(R Z6458 u88 88),Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R Z7632 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3884⟩,⟨⟨Z1308,(R Z5621 u100 100),Z1308,Z1308⟩,⟨(R u43 Z2247 43),(R Z6992 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3108 45),(R (R Z7762 u64 64) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩,Z4577⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5262 u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u22 (R u14 Z1539 14) 22),Z5784,(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨(R u113 Z2613 113),(R Z7425 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩,⟨⟨(R Z774 u80 80),(R Z5348 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1793 43),Z6044,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2820,Z7541,Z2820,Z2820⟩,Z3718⟩,⟨⟨(R u22 Z1112 22),Z5545,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u72 Z2085 72),Z6569,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2976,(R Z7655 u88 88),Z2976,Z2976⟩,Z4244⟩,⟨⟨Z1324,Z5651,Z1324,Z1324⟩,⟨(R u109 Z2316 109),(R Z7030 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z7788,Z3183,Z3183⟩,Z4636⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z5278 u100 100),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1582,(R Z5806 u100 100),Z1582,Z1582⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7447 u92 92),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3564⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u84 84),(R Z5379 u84 84),(R (R (R Z933 u66 66) u81 81) u84 84),(R (R (R Z933 u66 66) u81 81) u84 84)⟩,⟨Z1943,Z6306,Z1943,Z1943⟩,⟨Z2839,(R (R Z7577 u64 64) u88 88),Z2839,Z2839⟩,Z3763⟩,⟨⟨Z1187,(R Z5572 u112 112),Z1187,Z1187⟩,⟨Z2203,(R Z6934 u88 88),Z2203,Z2203⟩,⟨Z2996,(R (R Z7681 u64 64) u88 88),Z2996,Z2996⟩,Z4384⟩,⟨⟨(R Z1356 u92 92),(R (R Z5727 u93 93) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7193,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3205,Z7834,Z3205,Z3205⟩,(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u76 Z488 76),Z5295,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1620 u91 91) u93 93),(R Z5829 u112 112),(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,⟨Z2736,(R Z7488 u64 64),Z2736,Z2736⟩,Z3613⟩,⟨⟨Z998,(R (R Z5403 u84 84) u112 112),Z998,Z998⟩,⟨Z1993,(R Z6404 u88 88),Z1993,Z1993⟩,⟨Z2868,Z7602,Z2868,Z2868⟩,Z3860⟩,⟨⟨(R u22 Z1212 22),(R (R Z5603 u93 93) u112 112),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2227 107),Z6963,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3074 u64 64),Z7708,(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4520 u93 93) u100 100)⟩,⟨⟨(R u27 Z1418 27),(R Z5748 u93 93),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u113 Z2508 113),(R Z7238 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3255,(R Z5200 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5239,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u14 Z1525 14),Z5770,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2555 113),(R Z7411 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5331 u84 84) u100 100),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1731,Z5862,Z1731,Z1731⟩,⟨Z2795,(R Z7525 u92 92),Z2795,Z2795⟩,Z3677⟩,⟨⟨(R u22 Z1100 22),Z5520,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2050,(R Z6478 u88 88),Z2050,Z2050⟩,⟨Z2949,(R Z7639 u88 88),Z2949,Z2949⟩,Z4200⟩,⟨⟨Z1312,(R Z5627 u112 112),Z1312,Z1312⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7000 u64 64) u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u45 Z3124 45),Z7772,(R u45 Z3124 45),(R u45 Z3124 45)⟩,Z4588⟩⟩,⟨⟨⟨Z319,(R Z5266 u93 93),Z319,Z319⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5788,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨Z2628,(R Z7429 u88 88),Z2628,Z2628⟩,Z3493⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R (R Z5364 u84 84) u93 93) u100 100),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1849,(R Z6061 u92 92),Z1849,Z1849⟩,⟨Z2827,(R Z7560 u64 64),Z2827,Z2827⟩,Z3724⟩,⟨⟨(R u22 Z1119 22),Z5549,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6594,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2984,(R Z7662 u88 88),Z2984,Z2984⟩,(R (R Z4272 u84 84) u93 93)⟩,⟨⟨Z1330,(R Z5711 u93 93),Z1330,Z1330⟩,⟨(R u109 Z2326 109),Z7082,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3191,(R Z7793 u64 64),Z3191,Z3191⟩,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R Z5282 u100 100),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1586,(R Z5814 u100 100),Z1586,Z1586⟩,⟨Z2681,(R (R Z7452 u64 64) u92 92),Z2681,Z2681⟩,Z3572⟩,⟨⟨(R u27 Z954 27),(R (R (R Z5385 u84 84) u100 100) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1965,Z6316,Z1965,Z1965⟩,⟨Z2844,Z7584,Z2844,Z2844⟩,Z3800⟩,⟨⟨Z1192,Z5576,Z1192,Z1192⟩,⟨(R u43 Z2210 43),Z6938,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3005 43),(R (R Z7687 u64 64) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4408⟩,⟨⟨(R u27 Z1362 27),(R Z5736 u93 93),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7205 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3209,Z7843,Z3209,Z3209⟩,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u78 78),Z5299,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1625,Z5839,Z1625,Z1625⟩,⟨(R u22 Z2750 22),Z7495,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3617⟩,⟨⟨Z1007,(R Z5407 u84 84),Z1007,Z1007⟩,⟨Z1999,Z6414,Z1999,Z1999⟩,⟨Z2878,Z7608,Z2878,Z2878⟩,Z3866⟩,⟨⟨(R Z1226 u8 8),(R Z5608 u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u107 Z2233 107),(R Z6971 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3078 u64 64),(R Z7736 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4540 u93 93)⟩,⟨⟨Z1426,(R Z5752 u93 93),Z1426,Z1426⟩,⟨(R u113 Z2513 113),(R Z7248 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3262,(R Z5204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z226 65),Z5243,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u14 Z1529 14),Z5776,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u49 Z2576 49),Z7415,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3385⟩,⟨⟨(R u14 Z696 14),(R Z5337 u84 84),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1774,(R Z5866 u112 112),Z1774,Z1774⟩,⟨Z2806,(R (R Z7530 u64 64) u92 92),Z2806,Z2806⟩,Z3684⟩,⟨⟨(R u22 Z1104 22),(R Z5536 u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2055,(R (R Z6489 u64 64) u88 88),Z2055,Z2055⟩,⟨Z2959,(R (R Z7644 u88 88) u92 92),Z2959,Z2959⟩,(R Z4220 u100 100)⟩,⟨⟨Z1316,(R Z5638 u112 112),Z1316,Z1316⟩,⟨(R u45 Z2301 45),Z7005,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3139 109),Z7777,(R u109 Z3139 109),(R u109 Z3139 109)⟩,(R (R Z4604 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u72 Z328 72),Z5270,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u27 Z1573 27),(R Z5792 u100 100),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨Z2647,(R (R Z7433 u64 64) u88 88),Z2647,Z2647⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5369 u84 84) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1863 u4 4),(R Z6165 u64 64),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨Z2831,(R (R Z7568 u88 88) u92 92),Z2831,Z2831⟩,Z3739⟩,⟨⟨Z1154,(R (R Z5554 u100 100) u112 112),Z1154,Z1154⟩,⟨Z2155,Z6613,Z2155,Z2155⟩,⟨Z2988,(R (R Z7672 u64 64) u88 88),Z2988,Z2988⟩,(R (R Z4293 u84 84) u112 112)⟩,⟨⟨Z1340,(R Z5715 u93 93),Z1340,Z1340⟩,⟨(R u45 Z2331 45),(R Z7114 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3197,Z7808,Z3197,Z3197⟩,Z4672⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5287 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1590 27),(R Z5818 u112 112),(R u27 Z1590 27),(R u27 Z1590 27)⟩,⟨(R u113 Z2712 113),Z7459,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3579⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),(R (R Z5389 u84 84) u100 100),(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨Z1969,Z6342,Z1969,Z1969⟩,⟨Z2852,(R Z7591 u92 92),Z2852,Z2852⟩,Z3826⟩,⟨⟨(R Z1198 u88 88),(R Z5580 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u43 Z2216 43),(R Z6945 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3031 107),(R Z7694 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4428 u93 93)⟩,⟨⟨(R u27 Z1369 27),(R Z5740 u93 93),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7223,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3234 u64 64),Z4724⟩⟩,⟨⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5303 u112 112),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u16 Z1642 16),(R Z5846 u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2768,(R Z7503 u88 88),Z2768,Z2768⟩,Z3637⟩,⟨⟨(R u22 Z1050 22),(R (R Z5411 u84 84) u112 112),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z2012,Z6426,Z2012,Z2012⟩,⟨(R Z2888 u88 88),Z7619,(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z3876⟩,⟨⟨(R u27 Z1267 27),(R Z5612 u112 112),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2238 107),(R Z6975 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3095,(R Z7743 u92 92),Z3095,Z3095⟩,(R Z4556 u100 100)⟩,⟨⟨Z1471,(R (R Z5756 u100 100) u112 112),Z1471,Z1471⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7263,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3294,Z5222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27092 ok27092)
