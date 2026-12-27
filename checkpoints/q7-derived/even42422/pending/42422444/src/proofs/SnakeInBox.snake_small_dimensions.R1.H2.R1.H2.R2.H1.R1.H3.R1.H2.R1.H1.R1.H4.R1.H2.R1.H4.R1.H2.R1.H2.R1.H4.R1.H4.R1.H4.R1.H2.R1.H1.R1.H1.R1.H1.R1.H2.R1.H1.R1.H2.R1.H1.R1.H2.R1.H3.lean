import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s21204 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9150548926545760272430) (lf 286731) (lf 286731)) (node (lf 12684992669) (lf 4697735176) (lf 12684992669) (lf 12684992669)) (node (lf 2105561) (lf 7748371185964799000602) (lf 2105561) (lf 2105561)) (lf 3342663)) (node (node (lf 117659959279768) (lf 9372062995410194464846) (lf 117659959279768) (lf 117659959279768)) (node (lf 57729796874311) (lf 16778215432) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443662547) (lf 115459727441956) (lf 16443662547) (lf 16443662547)) (lf 3277179)) (node (node (lf 125906229502117) (lf 141300800765966) (lf 125906229502117) (lf 125906229502117)) (node (lf 16174948557) (lf 84664140333070) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 9002956971651933814852) (lf 68727731871803) (lf 68727731871803)) (lf 7379481334988652527632)) (node (node (lf 1482805) (lf 141302814277682) (lf 1482805) (lf 1482805)) (node (lf 67626072694859) (lf 738675003700232212) (lf 67626072694859) (lf 67626072694859)) (lf 3457297) (lf 6862999530218191224862))) (node (node (node (lf 5033385995) (lf 8043618185729653817398) (lf 5033385995) (lf 5033385995)) (node (lf 17114325167) (lf 84665750994952) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1098962979258777626) (lf 15369543845) (lf 15369543845)) (lf 3342675)) (node (node (lf 120409073901723) (lf 10804641800) (lf 120409073901723) (lf 120409073901723)) (node (lf 58829040082955) (lf 6051225687487578062860) (lf 58829040082955) (lf 58829040082955)) (node (lf 139104664461493) (lf 573478) (lf 139104664461493) (lf 139104664461493)) (lf 1143997876692082712)) (node (node (lf 57727112241161) (lf 107762944606228) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 1107970178647539726) (lf 1744981) (lf 1744981)) (node (lf 14020102025498824769596) (lf 16778215494) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 7600842268271616311320)) (node (node (lf 65424767508519) (lf 141300800766022) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 127550328455188) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077) (lf 9371873817837565493278))) (node (node (node (lf 112161730035853) (lf 9298276005921082507318) (lf 112161730035853) (lf 112161730035853)) (node (lf 2105529) (lf 1125990074983677960) (lf 2105529) (lf 2105529)) (node (lf 136905372803241) (lf 9002956948562189631514) (lf 136905372803241) (lf 136905372803241)) (lf 3162467)) (node (node (lf 990879889489084556) (lf 115459526115336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 100344237589254090412032012) (lf 882782497342373900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1684415537855774774) (lf 1126007667169984562) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1080956277062393896)) (node (node (lf 1417261) (lf 10805788698) (lf 1417261) (lf 1417261)) (node (lf 1098999269854716100) (lf 111055640870926) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056893) (lf 137453047332946) (lf 1056893) (lf 1056893)) (lf 6641584557038233780252)) (node (node (lf 12416622745) (lf 1098989370558283850) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 1098986069003108372) (lf 16980353237) (lf 16980353237)) (lf 3424553) (lf 9371765736944066543656))) (node (node (node (lf 44531361898509) (lf 9150548940839411433544) (lf 44531361898509) (lf 44531361898509)) (node (lf 125907840344261) (lf 111055641034760) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523751471) (lf 1107975676205776932) (lf 8523751471) (lf 8523751471)) (lf 3482023)) (node (node (lf 270365) (lf 10805673996) (lf 270365) (lf 270365)) (node (lf 5302181903) (lf 945832893065248780) (lf 5302181903) (lf 5302181903)) (node (lf 9372058511608756486326) (lf 1099005860212703282) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1135009369000796218)) (node (node (lf 3288670225) (lf 111061479538726) (lf 3288670225) (lf 3288670225)) (node (lf 8120901717) (lf 135247849635854) (lf 8120901717) (lf 8120901717)) (lf 3318163) (lf 8043681221830785957916)) (node (node (lf 4094124077) (lf 17248977012) (lf 4094124077) (lf 4094124077)) (node (lf 17114587343) (lf 14093533204) (lf 17114587343) (lf 17114587343)) (lf 3375425) (lf 9371864818334892130348)))) (node (node (node (node (lf 40133852274697) (lf 9150666020136072118318) (lf 40133852274697) (lf 40133852274697)) (node (lf 8523341883) (lf 90162369560584) (lf 8523341883) (lf 8523341883)) (node (lf 9445732885817342951584) (lf 9224110711864247484442) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244363)) (node (node (lf 84628054252200188107194376) (lf 9372081013107238862932) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128107132035269) (lf 882782497342078988) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007157) (lf 9224416962136467374116) (lf 2007157) (lf 2007157)) (lf 3473789)) (node (node (lf 125356406538405) (lf 1318926) (lf 125356406538405) (lf 125356406538405)) (node (lf 12470404365078758056002) (lf 115454224007182) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139105067032763) (lf 135253084520516) (lf 139105067032763) (lf 139105067032763)) (lf 8043618164838932889616)) (node (node (lf 64324987297813) (lf 141303753916466) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961290) (lf 84667093172244) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227925) (lf 7379535385880762466334))) (node (node (node (lf 42333143932939) (lf 9371864823832450269238) (lf 42333143932939) (lf 42333143932939)) (node (lf 96718788214909369626001440) (lf 10334978056) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1908841) (lf 107762474844186) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 119859250954395) (lf 84664610144264) (lf 119859250954395) (lf 119859250954395)) (node (lf 99740291233317385855918146) (lf 8559982881516640485388) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9298276040563618382004) (lf 1098993765584617510) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 819740898585133084)) (node (node (lf 128105521160357) (lf 127554154201108) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734814781461) (lf 909817289648668686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 9002956974950468698186) (lf 2089087) (lf 2089087)) (lf 9372026936926361485336)) (node (node (lf 16577454263) (lf 141302814277702) (lf 16577454263) (lf 16577454263)) (node (lf 8389369947) (lf 4698030100) (lf 8389369947) (lf 8389369947)) (lf 3178789) (lf 9150566932148176764958))) (node (node (node (lf 43432789811215) (lf 8043708259921224646714) (lf 43432789811215) (lf 43432789811215)) (node (lf 9445588753034933305504) (lf 135247849373704) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9150666052579048063144) (lf 9224416956638909235226) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309923)) (node (node (lf 1302559) (lf 141303619682312) (lf 1302559) (lf 1302559)) (node (lf 121509793849541) (lf 9395650572) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905775440055) (lf 573490) (lf 136905775440055) (lf 136905775440055)) (lf 918828887084392492)) (node (node (lf 11879686285) (lf 141298250432548) (lf 11879686285) (lf 11879686285)) (node (lf 52232641470535) (lf 134148203626510) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105597) (lf 135256305746036) (lf 2105597) (lf 2105597)) (lf 6862972507520915324956)) (node (node (lf 33539064487963) (lf 1157552661676752978) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087639) (lf 115454224416788) (lf 6376087639) (lf 6376087639)) (lf 3506477) (lf 7896107275837910876200))) (node (node (node (lf 936845490254913676) (lf 9372026965513663807564) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 116561924391109) (lf 1044946171204288520) (lf 116561924391109) (lf 116561924391109)) (node (lf 7181295663) (lf 1125990074983792676) (lf 7181295663) (lf 7181295663)) (lf 3211639)) (node (node (lf 1319069) (lf 88521021014030) (lf 1319069) (lf 1319069)) (node (lf 1712209) (lf 1125976880844423180) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445145505848) (lf 16509747250) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1135023662652096579)) (node (node (lf 11879702697) (lf 127554154201126) (lf 11879702697) (lf 11879702697)) (node (lf 8120901657) (lf 13556596750) (lf 8120901657) (lf 8120901657)) (lf 3449251) (lf 9150566931048665137180)) (node (node (lf 4094074909) (lf 17249026170) (lf 4094074909) (lf 4094074909)) (node (lf 1056857) (lf 1099005860212703252) (lf 1056857) (lf 1056857)) (lf 3522881) (lf 7896026214343152943150)))) (node (node (node (node (lf 1188989885655154697) (lf 9372080992216517935150) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8523341855) (lf 111055640625160) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 945840589646381082) (lf 1990885) (lf 1990885)) (lf 3457357)) (node (node (lf 50029859676187) (lf 9372026973210245202010) (lf 50029859676187) (lf 50029859676187)) (node (lf 127557309112516) (lf 9395355660) (lf 127557309112516) (lf 127557309112516)) (node (lf 68727329169461) (lf 9224480012531250675748) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)) (node (node (lf 1324087979945549858) (lf 137449758998542) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 120410953392339) (lf 738675003700232206) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052860663513274) (lf 13556596806) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 9371873810140984098832)) (node (node (lf 103366442524836) (lf 1157540566109143108) (lf 103366442524836) (lf 103366442524836)) (node (lf 122610245066955) (lf 1098962979258581012) (lf 122610245066955) (lf 122610245066955)) (lf 3408153) (lf 8855274911780210950174))) (node (node (node (lf 42334217707533) (lf 9371900852629469298742) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564833) (lf 90162503909384) (lf 1564833) (lf 1564833)) (node (lf 66527500509225) (lf 10335338522) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 33537051025429) (lf 10804838408) (lf 33537051025429) (lf 33537051025429)) (node (lf 99740291233317385788735498) (lf 8560027917512914272268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 16778215462) (lf 2023543) (lf 2023543)) (lf 963856087936163868)) (node (node (lf 127555698237604) (lf 137449758998548) (lf 127555698237604) (lf 127555698237604)) (node (lf 102762974726248130400518164) (lf 1098968476816801806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578889951) (lf 135253487173706) (lf 140204578889951) (lf 140204578889951)) (lf 6862900449926877265948)) (node (node (lf 3825639449) (lf 141303619682374) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 409620) (lf 6241820701) (lf 6241820701)) (lf 3326245) (lf 7600842277067709333544))) (node (node (node (lf 43433863667727) (lf 8855419042361449857082) (lf 43433863667727) (lf 43433863667727)) (node (lf 680003) (lf 115454224252936) (lf 680003) (lf 680003)) (node (lf 9150666052578913616040) (lf 9076897047244492931098) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342697)) (node (node (lf 10551960966121102983182) (lf 88520081588236) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 990906280989769868) (lf 882782497476739084) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204310323383) (lf 945866977925742642) (lf 140204310323383) (lf 140204310323383)) (lf 1135006070465912884)) (node (node (lf 846773498580074636) (lf 17248321572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856248672326) (lf 1044942872669356046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3187075) (lf 9371756723147742019612)) (node (node (lf 11585104751533025091610) (lf 1157559258746617938) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604055) (lf 135247849635860) (lf 8523604055) (lf 8523604055)) (lf 3277107) (lf 8855364989270316662824))) (node (node (node (lf 46731190542357) (lf 9150548944137946316878) (lf 46731190542357) (lf 46731190542357)) (node (lf 47834058006599) (lf 1044950569250865160) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648386740366983214) (lf 909817289648947236) (lf 1648386740366983214) (lf 1648386740366983214)) (lf 3408249)) (node (node (lf 319523) (lf 10804936718) (lf 319523) (lf 319523)) (node (lf 5436448785) (lf 115458116829196) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554745) (lf 13153910852) (lf 136905775554745) (lf 136905775554745)) (lf 5829873768000938803216)) (node (node (lf 11879686289) (lf 141303619682342) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 14093533198) (lf 14564368585) (lf 14564368585)) (lf 3178761) (lf 6862945487022662680606)) (node (node (lf 8389107741) (lf 1157562559697469558) (lf 8389107741) (lf 8389107741)) (node (lf 1827033) (lf 16778215444) (lf 1827033) (lf 1827033)) (lf 3260741) (lf 8855337970971087274030)))) (node (node (node (node (lf 1812045835) (lf 9371864822732938641460) (lf 1812045835) (lf 1812045835)) (node (lf 17114325179) (lf 134148203380744) (lf 17114325179) (lf 17114325179)) (node (lf 15638241477) (lf 84667093368858) (lf 15638241477) (lf 15638241477)) (lf 3195219)) (node (node (lf 50031738740763) (lf 9372081032898448162936) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 1044912086343385100) (lf 1663051) (lf 1663051)) (node (lf 139104933028053) (lf 945863679390810150) (lf 139104933028053) (lf 139104933028053)) (lf 702640711203520528)) (node (node (lf 31338833174565) (lf 10804838420) (lf 31338833174565) (lf 31338833174565)) (node (lf 119861130461395) (lf 945840589646282766) (lf 119861130461395) (lf 119861130461395)) (node (lf 2072701) (lf 15570108486) (lf 2072701) (lf 2072701)) (lf 8043483061248158040088)) (node (node (lf 134153036538020) (lf 13154394180) (lf 134153036538020) (lf 134153036538020)) (node (lf 120410684874907) (lf 11006148628) (lf 120410684874907) (lf 120410684874907)) (lf 3522841) (lf 7600959365160463040542))) (node (node (node (lf 112711552966797) (lf 9371927874227233570870) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548449) (lf 945846087204503560) (lf 1548449) (lf 1548449)) (node (lf 136904835915977) (lf 111061009776666) (lf 136904835915977) (lf 136904835915977)) (lf 3473761)) (node (node (lf 51129237020685) (lf 107762944606216) (lf 51129237020685) (lf 51129237020685)) (node (lf 14631403723) (lf 76970511876108) (lf 14631403723) (lf 14631403723)) (node (lf 69826975031351) (lf 1044942872669356082) (lf 69826975031351) (lf 69826975031351)) (lf 1144000075715338268)) (node (node (lf 12483674284) (lf 88521021374490) (lf 12483674284) (lf 12483674284)) (node (lf 134704738771141) (lf 311310) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118423230) (lf 127557442535506) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 8855148809891132719132)) (node (node (lf 8120639513) (lf 141304022384710) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 107756837699604) (lf 14832853205) (lf 14832853205)) (lf 3260711) (lf 7822230227550390878248))) (node (node (node (lf 9961593105864873598986) (lf 8855365006862502707272) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1459208065542299714) (lf 135247849472008) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523751531) (lf 909817289648685092) (lf 8523751531) (lf 8523751531)) (lf 3309935)) (node (node (lf 14966579355) (lf 909815644810723340) (lf 14966579355) (lf 14966579355)) (node (lf 5302214727) (lf 107761535320076) (lf 5302214727) (lf 5302214727)) (node (lf 9372063017957968363702) (lf 1126010965704917042) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1135007169977540662)) (node (node (lf 12752126127) (lf 17247387686) (lf 12752126127) (lf 12752126127)) (node (lf 5973401685) (lf 115454224416782) (lf 5973401685) (lf 5973401685)) (lf 3252619) (lf 9150422815860589019164)) (node (node (lf 16845889723) (lf 1157559260223012968) (lf 16845889723) (lf 16845889723)) (node (lf 14967070927) (lf 13556596756) (lf 14967070927) (lf 14967070927)) (lf 3359035) (lf 9372026945722454507560))) (node (node (node (lf 1243039680132481045) (lf 9371927887421373104206) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1468220762757849154) (lf 15570108424) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 140753663295664) (lf 111061680865316) (lf 140753663295664) (lf 140753663295664)) (lf 3539321)) (node (node (lf 1315079681179164706) (lf 17247551502) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14027448525) (lf 135249326424076) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979483) (lf 9076707919149887209540) (lf 69827377979483) (lf 69827377979483)) (lf 7379409277394614468624)) (node (node (lf 11289668611578937106466) (lf 111061479538738) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1794139) (lf 16375513102) (lf 1794139) (lf 1794139)) (lf 3293453) (lf 6715398556030482104350)) (node (node (lf 16980091067) (lf 1107962482066030600) (lf 16980091067) (lf 16980091067)) (node (lf 1810641) (lf 738675004639838234) (lf 1810641) (lf 1810641)) (lf 3211591) (lf 8855364992568851546158))))) (node (node (node (node (node (lf 548875) (lf 9371909855430677545006) (lf 548875) (lf 548875)) (node (lf 16980091053) (lf 127550328258568) (lf 16980091053) (lf 16980091053)) (node (lf 1777825) (lf 90170288537626) (lf 1777825) (lf 1777825)) (lf 3424585)) (node (node (lf 1253401) (lf 9372081009808703979598) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 693631310173945868) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846348531) (lf 9076743930354720194596) (lf 16846348531) (lf 16846348531)) (lf 3342715)) (node (node (lf 98967590600869) (lf 115459526115342) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027432081) (lf 107756703088654) (lf 14027432081) (lf 14027432081)) (node (lf 69827243499579) (lf 9076743947946906239044) (lf 69827243499579) (lf 69827243499579)) (lf 7600842263873569800208)) (node (node (lf 29140480991253) (lf 1318962) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 84664945688596) (lf 50033349713947) (lf 50033349713947)) (lf 3490065) (lf 7822230222052832739358))) (node (node (node (lf 1155085) (lf 8855337975369133785142) (lf 1155085) (lf 1155085)) (node (lf 516153) (lf 84667093172232) (lf 516153) (lf 516153)) (node (lf 1099005867796758692) (lf 1107970178647736346) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391829)) (node (node (lf 102265185861787) (lf 17247092744) (lf 102265185861787) (lf 102265185861787)) (node (lf 58829979639883) (lf 693631311784656908) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104664330421) (lf 13556596774) (lf 139104664330421) (lf 139104664330421)) (lf 711654507528044572)) (node (node (lf 57727112224777) (lf 10805100564) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 90162503909390) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153060609606975708) (lf 1126035154961088582) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 9371765728147973521432)) (node (node (lf 34638307680295) (lf 115459526115398) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675162) (lf 311316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359007) (lf 8043735266125826129950))) (node (node (node (lf 918828892453732493) (lf 9372062982216054931510) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450145) (lf 107756703236104) (lf 1450145) (lf 1450145)) (node (lf 132506789159081) (lf 9224317877447106904090) (lf 132506789159081) (lf 132506789159081)) (lf 3195235)) (node (node (lf 990895282853224602) (lf 127554154201096) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12249052440094493458444) (lf 76970511974412) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905775538391) (lf 111055641034802) (lf 136905775538391) (lf 136905775538391)) (lf 1116985074618228776)) (node (node (lf 1351112876781576204) (lf 17248239642) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1761367) (lf 115454224252942) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 134155988795496) (lf 1056889) (lf 1056889)) (lf 8043537106642709839900)) (node (node (lf 16711622837) (lf 1157560357721391178) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 1107993268392067092) (lf 16980353229) (lf 16980353229)) (lf 3457321) (lf 8043618178033072422952))) (node (node (node (lf 82209907429036952849072140) (lf 9371909869724328706120) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 125908377215173) (lf 127550328717320) (lf 125908377215173) (lf 125908377215173)) (node (lf 7583948847) (lf 1125990074983694372) (lf 7583948847) (lf 7583948847)) (lf 3178869)) (node (node (lf 270361) (lf 17248124940) (lf 270361) (lf 270361)) (node (lf 122059751022794) (lf 9395814412) (lf 122059751022794) (lf 122059751022794)) (node (lf 2039929) (lf 1108013059601662002) (lf 2039929) (lf 2039929)) (lf 1080973869248479299)) (node (node (lf 7583703081) (lf 141300800765990) (lf 7583703081) (lf 7583703081)) (node (lf 5973385241) (lf 137447141326862) (lf 5973385241) (lf 5973385241)) (lf 3326211) (lf 9371864809538799108124)) (node (node (lf 4094124061) (lf 16510099574) (lf 4094124061) (lf 4094124061)) (node (lf 14966972575) (lf 1098993765584617492) (lf 14966972575) (lf 14966972575)) (lf 3408193) (lf 9372026947921477763116)))) (node (node (node (node (lf 40134926016521) (lf 9372026949020989390894) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228309023) (lf 2550300680) (lf 4228309023) (lf 4228309023)) (node (lf 876611) (lf 84665751093274) (lf 876611) (lf 876611)) (lf 3293515)) (node (node (lf 118759605141657) (lf 9150666042126304673878) (lf 118759605141657) (lf 118759605141657)) (node (lf 128107668906181) (lf 76970511679500) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727597867093) (lf 134151425392676) (lf 68727597867093) (lf 68727597867093)) (lf 3506557)) (node (node (lf 125356406571173) (lf 134151224066062) (lf 125356406571173) (lf 125356406571173)) (node (lf 1522263958689046594) (lf 127550328307726) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204578660539) (lf 137452107808836) (lf 140204578660539) (lf 140204578660539)) (lf 7600959357463881646096)) (node (node (lf 93091568025198314593222676) (lf 141304022384690) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357895706) (lf 945840589646282772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277077) (lf 7822257243650597011486))) (node (node (node (lf 42334217674763) (lf 7896134305132256542774) (lf 42334217674763) (lf 42334217674763)) (node (lf 1564861) (lf 1098962979258581000) (lf 1564861) (lf 1564861)) (node (lf 66528037642313) (lf 9076680874462378754074) (lf 66528037642313) (lf 66528037642313)) (lf 3539287)) (node (node (lf 119859250970779) (lf 88521021014024) (lf 119859250970779) (lf 119859250970779)) (node (lf 99739700883462732043010058) (lf 84671790792716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150688575524852891828) (lf 15570108454) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 837755297094647836)) (node (node (lf 101166882300068) (lf 1318932) (lf 101166882300068) (lf 101166882300068)) (node (lf 64327135158293) (lf 945846087204503566) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523833463) (lf 9076743951245441122378) (lf 8523833463) (lf 8523833463)) (lf 6346391615862070296604)) (node (node (lf 135252682408119) (lf 1318982) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869853) (lf 111055640870932) (lf 6241869853) (lf 6241869853)) (lf 3195173) (lf 9298140884738121613342))) (node (node (node (lf 43433863553039) (lf 9298086856935755857978) (lf 43433863553039) (lf 43433863553039)) (node (lf 565315) (lf 107756703334408) (lf 565315) (lf 565315)) (node (lf 8855486620552901755048) (lf 134150754304026) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342691)) (node (node (lf 34636696870927) (lf 141303753916424) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713566560397) (lf 1098955282677383180) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775308983) (lf 134148203790386) (lf 136905775308983) (lf 136905775308983)) (lf 954857684640227372)) (node (node (lf 12684992677) (lf 90170758578212) (lf 12684992677) (lf 12684992677)) (node (lf 65426781003847) (lf 107756837699598) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105593) (lf 137455329034356) (lf 2105593) (lf 2105593)) (lf 7822230220953321111580)) (node (node (lf 67624059232307) (lf 14094180434) (lf 67624059232307) (lf 67624059232307)) (node (lf 8523604059) (lf 127550328717332) (lf 8523604059) (lf 8523604059)) (lf 3522861) (lf 8855337967672552390696))) (node (node (node (lf 114361021759633) (lf 9372062994310682837068) (lf 114361021759633) (lf 114361021759633)) (node (lf 125358017413317) (lf 13556596744) (lf 125358017413317) (lf 125358017413317)) (node (lf 8523472943) (lf 8560172045895129923620) (lf 8523472943) (lf 8523472943)) (lf 3252619)) (node (node (lf 1319065) (lf 90170758299662) (lf 1319065) (lf 1319065)) (node (lf 5436465169) (lf 8560199054298754662412) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 16778215474) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144030862041055299)) (node (node (lf 11879702673) (lf 141302814277670) (lf 11879702673) (lf 11879702673)) (node (lf 14564384981) (lf 1098989367538040846) (lf 14564384981) (lf 14564384981)) (lf 3482023) (lf 9298140883638609985564)) (node (node (lf 8389107765) (lf 1157560360539963508) (lf 8389107765) (lf 8389107765)) (node (lf 729121) (lf 1126027458379579412) (lf 729121) (lf 729121)) (lf 3547567) (lf 9150404811357684154414)))) (node (node (node (node (lf 1188989886728896521) (lf 9371765743541136310324) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819325111) (lf 115454224007176) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 10335076378) (lf 1990887) (lf 1990887)) (lf 3490125)) (node (node (lf 32437539397643) (lf 9298276037806919712880) (lf 32437539397643) (lf 32437539397643)) (node (lf 127557845983428) (lf 1098955282677088268) (lf 127557845983428) (lf 127557845983428)) (node (lf 1675405039931916340) (lf 107756703334438) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441023)) (node (node (lf 1324087980348203042) (lf 141304022384654) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 133605361361107) (lf 84665750994958) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144052860663316666) (lf 1107996566926999622) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9372026932528314974224)) (node (node (lf 1098981675520925860) (lf 1044942876494856260) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003676356811) (lf 1107970178647539732) (lf 138003676356811) (lf 138003676356811)) (lf 3424537) (lf 9150422816960100646942))) (node (node (node (lf 9887797121270329483274) (lf 8855401025763917086774) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 2105535) (lf 90163309215752) (lf 2105535) (lf 2105535)) (node (lf 1621357445551554600) (lf 1098962979258941466) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375457)) (node (node (lf 51129237069845) (lf 3355713544) (lf 51129237069845) (lf 51129237069845)) (node (lf 120410416455883) (lf 90169349013516) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827109511255) (lf 107756837699634) (lf 69827109511255) (lf 69827109511255)) (lf 981870486714081308)) (node (node (lf 127555698294953) (lf 738678859909857306) (lf 127555698294953) (lf 127555698294953)) (node (lf 119311307530437) (lf 1107975676205760526) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204578889919) (lf 137452510462026) (lf 140204578889919) (lf 140204578889919)) (lf 7822131141761518780444)) (node (node (lf 8120639541) (lf 135250735710278) (lf 8120639541) (lf 8120639541)) (node (lf 8389369933) (lf 134148203626516) (lf 8389369933) (lf 8389369933)) (lf 3162407) (lf 8855220874082240544808))) (node (node (node (lf 9961448981879765196810) (lf 9150566947541339553850) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1613893) (lf 127550328553480) (lf 1613893) (lf 1613893)) (node (lf 1007723) (lf 9224470999834437779482) (lf 1007723) (lf 1007723)) (lf 3211631)) (node (node (lf 10551960982613844549658) (lf 141296639721484) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 990906280989720716) (lf 7453367388276404027404) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140204310192311) (lf 13556596786) (lf 140204310192311) (lf 140204310192311)) (lf 1144013269854871604)) (node (node (lf 1433647) (lf 1125990077601628196) (lf 1433647) (lf 1433647)) (node (lf 14564384979) (lf 13153894414) (lf 14564384979) (lf 14564384979)) (lf 3195139) (lf 9371765730346996776988)) (node (node (lf 12685107355) (lf 1157560358258262098) (lf 12685107355) (lf 12685107355)) (node (lf 6376054815) (lf 137447141326868) (lf 6376054815) (lf 6376054815)) (lf 3309875) (lf 9150512894450206359592))) (node (node (node (lf 46732801155093) (lf 9371909873022863589454) (lf 46732801155093) (lf 46732801155093)) (node (lf 12027664488512367419458) (lf 14093533192) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1648386739964330030) (lf 11006427172) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3424633)) (node (node (lf 417827) (lf 17247387662) (lf 417827) (lf 417827)) (node (lf 7583965257) (lf 9002956940865608237068) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302812229816) (lf 1107993268392083524) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6862891436130552741904)) (node (node (lf 16174686381) (lf 141303753916454) (lf 16174686381) (lf 16174686381)) (node (lf 16711885013) (lf 1108000964973576206) (lf 16711885013) (lf 16711885013)) (lf 3293449) (lf 8043537107742221467678)) (node (node (lf 12685107381) (lf 76968364179464) (lf 12685107381) (lf 12685107381)) (node (lf 1827025) (lf 1126034055449444372) (lf 1827025) (lf 1827025)) (lf 3293509) (lf 9150485876150976970798)))) (node (node (node (node (lf 5033271307) (lf 9298239976024551850036) (lf 5033271307) (lf 5033271307)) (node (lf 12819292335) (lf 135247849226248) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 945840589646479386) (lf 15638241445) (lf 15638241445)) (lf 3227987)) (node (node (lf 50031738707979) (lf 17247248398) (lf 50031738707979) (lf 50031738707979)) (node (lf 43435877294091) (lf 9395404812) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104933028021) (lf 1044942872669356070) (lf 139104933028021) (lf 139104933028021)) (lf 702645109250031640)) (node (node (lf 22542605918217) (lf 17247289364) (lf 22542605918217) (lf 22542605918217)) (node (lf 133055269994707) (lf 1044919782924828686) (lf 133055269994707) (lf 133055269994707)) (node (lf 14020102025499227619388) (lf 1099005860212703302) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 6862900447727854010392)) (node (node (lf 1098981675520925860) (lf 17248583748) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003407855771) (lf 107756703236116) (lf 138003407855771) (lf 138003407855771)) (lf 3244315) (lf 8043681222930297585694))) (node (node (node (lf 94568470151309) (lf 9150666024534118629430) (lf 94568470151309) (lf 94568470151309)) (node (lf 2105533) (lf 1044925280483049480) (lf 2105533) (lf 2105533)) (node (lf 128108608430249) (lf 9224281848650087874586) (lf 128108608430249) (lf 128108608430249)) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 10805100552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14631420107) (lf 1044912086343532556) (lf 14631420107) (lf 14631420107)) (node (lf 1684415537923154006) (lf 13153894450) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 837756396606275614)) (node (node (lf 1425580) (lf 909815645750247450) (lf 1425580) (lf 1425580)) (node (lf 134705007206597) (lf 135247849373710) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153061708849987774) (lf 9003056058540317540434) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 9150296715071022415900)) (node (node (lf 12416639145) (lf 1044946175029739594) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 945863679390810132) (lf 14832853197) (lf 14832853197)) (lf 3309863) (lf 7379517376979811090472))) (node (node (node (lf 1187857) (lf 9371873840927309676616) (lf 1187857) (lf 1187857)) (node (lf 1459212463588810818) (lf 137447141163016) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 7584178255) (lf 945846087204519972) (lf 7584178255) (lf 7584178255)) (lf 3342703)) (node (node (lf 122608365592731) (lf 945844441829752844) (lf 122608365592731) (lf 122608365592731)) (node (lf 43435743043599) (lf 9002893890470824935436) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372063017957968232630) (lf 14093533234) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144014369366499382)) (node (node (lf 3288719377) (lf 107762944606246) (lf 3288719377) (lf 3288719377)) (node (lf 5973401673) (lf 127550328717326) (lf 5973401673) (lf 5973401673)) (lf 3260675) (lf 9297996768450533867548)) (node (node (lf 16845856923) (lf 1157560359734657128) (lf 16845856923) (lf 16845856923)) (node (lf 17114587355) (lf 1098989367538040852) (lf 17114587355) (lf 17114587355)) (lf 3440955) (lf 9372062974519473537064))) (node (node (node (lf 1243039680132513813) (lf 9150666037728258162766) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1646665) (lf 1108013059601661960) (lf 1646665) (lf 1646665)) (node (lf 1153054011328954544) (lf 9076707901557701165092) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3187075)) (node (node (lf 1315079681447600162) (lf 111055640731662) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14027448521) (lf 137448349712396) (lf 14027448521) (lf 14027448521)) (node (lf 69827377979451) (lf 9224281871739832057924) (lf 69827377979451) (lf 69827377979451)) (lf 7600770206279531741200)) (node (node (lf 1378131176279400482) (lf 141300800766002) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 67626206978123) (lf 16509747214) (lf 67626206978123) (lf 67626206978123)) (lf 3211535) (lf 6862972508620426952734)) (node (node (lf 12685058221) (lf 1342291976) (lf 12685058221) (lf 12685058221)) (node (lf 2105565) (lf 7231862351899992031258) (lf 2105565) (lf 2105565)) (lf 3227975) (lf 9150512897748741242926))))) (node (node (node (node (node (lf 141841429446666) (lf 8855419035764380090414) (lf 141841429446666) (lf 141841429446666)) (node (lf 4228341815) (lf 114696) (lf 4228341815) (lf 4228341815)) (node (lf 2105553) (lf 9002749782979330211866) (lf 2105553) (lf 2105553)) (lf 3457353)) (node (node (lf 10330573028833030774804) (lf 9298239993616737894484) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 57729259970569) (lf 738667307118739468) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 9224317882944665042980) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 1026919682631073957) (lf 141301337702414) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728595) (lf 4697784334) (lf 1728595) (lf 1728595)) (node (lf 13946306041455445885018) (lf 127556503011396) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 7822230214356251344912)) (node (node (lf 64324987412517) (lf 2105394) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694811) (lf 84665750994964) (lf 67626072694811) (lf 67626072694811)) (lf 3522833) (lf 8043591150937750011934))) (node (node (node (lf 15944059559947) (lf 9150485880549023481910) (lf 15944059559947) (lf 15944059559947)) (node (lf 499761) (lf 945840589646282760) (lf 499761) (lf 499761)) (node (lf 16577798375) (lf 1125984577425653786) (lf 16577798375) (lf 16577798375)) (lf 3539285)) (node (node (lf 119857371906203) (lf 10804690952) (lf 119857371906203) (lf 119857371906203)) (node (lf 58829174300683) (lf 7231817308207136849932) (lf 58829174300683) (lf 58829174300683)) (node (lf 9298276040563618513108) (lf 1044950569250865190) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 774704902311346204)) (node (node (lf 89464347826477860678565896) (lf 111061479538708) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132995624981) (lf 90163309215758) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609606779068) (lf 8560235117180634153034) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 8043618169236979400728)) (node (node (lf 65424633258023) (lf 141301337702470) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 134148203528212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927) (lf 8043744273325080887326))) (node (node (node (lf 25839664226315) (lf 9372080996614564446262) (lf 25839664226315) (lf 25839664226315)) (node (lf 2105521) (lf 127550328455176) (lf 2105521) (lf 2105521)) (node (lf 136904835670185) (lf 127553684439066) (lf 136904835670185) (lf 136904835670185)) (lf 3228003)) (node (node (lf 8117414157133615939724) (lf 141302814277640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12249052440094493409292) (lf 909804095509250060) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140204444672215) (lf 115454224416818) (lf 140204444672215) (lf 140204444672215)) (lf 810742495423397932)) (node (node (lf 11068316686594672459788) (lf 1157560354500165658) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 48934106587207) (lf 127550328553486) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056881) (lf 137454523727976) (lf 1056881) (lf 1056881)) (lf 8043555121041219354652)) (node (node (lf 16711622825) (lf 1157562556744679498) (lf 16711622825) (lf 16711622825)) (node (lf 14832738461) (lf 1126007667169984532) (lf 14832738461) (lf 14832738461)) (lf 3522857) (lf 7600959370658021179432))) (node (node (node (lf 82209907429036952849072136) (lf 9372026963314640552008) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 125908377247941) (lf 573448) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523702351) (lf 909817289648783396) (lf 8523702351) (lf 8523702351)) (lf 3277173)) (node (node (lf 270353) (lf 1157562552583929868) (lf 270353) (lf 270353)) (node (lf 122059751022794) (lf 1098955282677547020) (lf 122059751022794) (lf 122059751022794)) (node (lf 66528440393833) (lf 1126027458379579442) (lf 66528440393833) (lf 66528440393833)) (lf 1117002666804314179)) (node (node (lf 7583703057) (lf 115459526115366) (lf 7583703057) (lf 7583703057)) (node (lf 8120901705) (lf 945866977925742606) (lf 8120901705) (lf 8120901705)) (lf 3350935) (lf 8043735265026314502172)) (node (node (lf 8389107771) (lf 17248993398) (lf 8389107771) (lf 8389107771)) (node (lf 778329) (lf 1108000964973576212) (lf 778329) (lf 778329)) (lf 3440961) (lf 7600869301964008489006)))) (node (node (node (node (lf 40134926082057) (lf 9298276001523035996206) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341879) (lf 3355607048) (lf 8523341879) (lf 8523341879)) (node (lf 194620672196642) (lf 882790193923670042) (lf 194620672196642) (lf 194620672196642)) (lf 3342667)) (node (node (lf 1269787) (lf 9298276023513268551766) (lf 1269787) (lf 1269787)) (node (lf 1044953874766045380) (lf 909804095508955148) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 68727597867061) (lf 135250937036836) (lf 68727597867061) (lf 68727597867061)) (lf 3539325)) (node (node (lf 30239724216359) (lf 141303619682318) (lf 30239724216359) (lf 30239724216359)) (node (lf 1522266157712302146) (lf 163854) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 138005018534075) (lf 9224480030123436720196) (lf 138005018534075) (lf 138005018534075)) (lf 9371864802941729341456)) (node (node (lf 134702591025317) (lf 107762944622660) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733439179) (lf 1044919782924828692) (lf 121510733439179) (lf 121510733439179)) (lf 3293461) (lf 7896044219945569435678))) (node (node (node (lf 24740957921293) (lf 8855364996966898057270) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564857) (lf 1107970178647539720) (lf 1564857) (lf 1564857)) (node (lf 66528037642281) (lf 945840589646643226) (lf 66528037642281) (lf 66528037642281)) (lf 3391835)) (node (node (lf 1286173) (lf 84671052595208) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 9002704739286475030540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298262528114529304756) (lf 16375513126) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 918820090991370268)) (node (node (lf 1044936280432255140) (lf 2105364) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 64327135043605) (lf 1044925280483049486) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800671) (lf 127556905664586) (lf 8523800671) (lf 8523800671)) (lf 6641539521041959993372)) (node (node (lf 3825655833) (lf 2105414) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 115454224252948) (lf 6241820749) (lf 6241820749)) (lf 3260709) (lf 9371927861033094037534))) (node (node (node (lf 25840603750411) (lf 9371873833230728282170) (lf 25840603750411) (lf 25840603750411)) (node (lf 581699) (lf 4698030088) (lf 581699) (lf 581699)) (node (lf 9150634525732254580904) (lf 135250265948186) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211625)) (node (node (lf 52228882915343) (lf 88520081391628) (lf 52228882915343) (lf 52228882915343)) (node (lf 121509793849485) (lf 1107962482066341900) (lf 121509793849485) (lf 121509793849485)) (node (lf 140204310421719) (lf 135247849635890) (lf 140204310421719) (lf 140204310421719)) (lf 1135001672419401772)) (node (node (lf 11611185293) (lf 909817295487451172) (lf 11611185293) (lf 11611185293)) (node (lf 12618104422856315822162) (lf 909834881834975246) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2105585) (lf 137455463252086) (lf 2105585) (lf 2105585)) (lf 8043591149838238384156)) (node (node (lf 67624193450035) (lf 17248698450) (lf 67624193450035) (lf 67624193450035)) (node (lf 6376087583) (lf 573460) (lf 6376087583) (lf 6376087583)) (lf 3162419) (lf 9371846801737359360040))) (node (node (node (lf 936845490254913676) (lf 9372081008709192351820) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 125358554284229) (lf 1107996566926999560) (lf 125358554284229) (lf 125358554284229)) (node (lf 1648386740367212622) (lf 107763145932836) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3277175)) (node (node (lf 1319057) (lf 10804838414) (lf 1319057) (lf 1319057)) (node (lf 5436448841) (lf 111060070252556) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554793) (lf 1126034055449444402) (lf 136905775554793) (lf 136905775554793)) (lf 1117024657037197379)) (node (node (lf 16174686383) (lf 1318950) (lf 16174686383) (lf 16174686383)) (node (lf 14564384969) (lf 1107996566926999566) (lf 14564384969) (lf 14564384969)) (lf 3514795) (lf 9371927859933582409756)) (node (node (lf 4094009373) (lf 1157562559563251828) (lf 4094009373) (lf 4094009373)) (node (lf 106390194915959185433296928) (lf 16375513108) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821) (lf 8043618181331607306286)))) (node (node (node (node (lf 1188989886728962057) (lf 8043618184630142189620) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819325103) (lf 127550328307720) (lf 12819325103) (lf 12819325103)) (node (lf 16242229476) (lf 1107970178647638042) (lf 16242229476) (lf 16242229476)) (lf 3539277)) (node (node (lf 50029725442059) (lf 9372063014101892137072) (lf 50029725442059) (lf 50029725442059)) (node (lf 127557846040777) (lf 76968364245004) (lf 127557846040777) (lf 127557846040777)) (node (lf 1675407238955171892) (lf 409638) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506559)) (node (node (lf 1384489) (lf 88521021014036) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 882790193923571726) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135045111048782010) (lf 14093533254) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 5829873772398985314328)) (node (node (lf 134153036562613) (lf 13153894433) (lf 134153036562613) (lf 134153036562613)) (node (lf 122610245001371) (lf 1125984577425457172) (lf 122610245001371) (lf 122610245001371)) (lf 3473689) (lf 9297996769550045495326))) (node (node (node (lf 9887797121271134789642) (lf 9371909859828724056118) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1548473) (lf 882795691481792520) (lf 1548473) (lf 1548473)) (node (lf 1621361843598065704) (lf 1107970178647900186) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408225)) (node (node (lf 33537051025421) (lf 10804936712) (lf 33537051025421) (lf 33537051025421)) (node (lf 119860593524939) (lf 76969169698828) (lf 119860593524939) (lf 119860593524939)) (node (lf 69827109511223) (lf 909834881834975282) (lf 69827109511223) (lf 69827109511223)) (lf 1116978477548462108)) (node (node (lf 1044936280432255140) (lf 88521021112346) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 121510330785989) (lf 1125990074983677966) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310257855) (lf 9076897073632771997770) (lf 140204310257855) (lf 140204310257855)) (lf 7895918118056491204636)) (node (node (lf 3825541145) (lf 141303753916486) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 135247849472020) (lf 6241755165) (lf 6241755165)) (lf 3211559) (lf 9150368779262130241576))) (node (node (node (lf 9961593097067841052682) (lf 9298140900131284402234) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 46734412161093) (lf 409608) (lf 46734412161093) (lf 46734412161093)) (node (lf 876619) (lf 9224480007033692536858) (lf 876619) (lf 876619)) (lf 3244399)) (node (node (lf 10551960982613844549646) (lf 88520081686540) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1695823) (lf 7748515293456293724172) (lf 1695823) (lf 1695823)) (node (lf 135805189939383) (lf 1098989367538040882) (lf 135805189939383) (lf 135805189939383)) (lf 1080963973643788342)) (node (node (lf 3288719399) (lf 1157562554194542628) (lf 3288719399) (lf 3288719399)) (node (lf 16577650899) (lf 1098986069003108366) (lf 16577650899) (lf 16577650899)) (lf 3219847) (lf 8043618171436002656284)) (node (node (lf 16845873339) (lf 1157562557281550418) (lf 16845873339) (lf 16845873339)) (node (lf 8523603999) (lf 945866977925742612) (lf 8523603999) (lf 8523603999)) (lf 3326259) (lf 8855401018067335692328))) (node (node (node (lf 46732801187861) (lf 8855419053356566134862) (lf 46732801187861) (lf 46732801187861)) (node (lf 1468216364308684866) (lf 1098993765584617480) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1974385) (lf 7748542328248197529636) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 1351717) (lf 107762944606222) (lf 1351717) (lf 1351717)) (node (lf 5436416017) (lf 127552744914956) (lf 5436416017) (lf 5436416017)) (node (lf 9445854496202495295672) (lf 111063828348996) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8043483056850111528976)) (node (node (lf 16174686377) (lf 141304022384678) (lf 16174686377) (lf 16174686377)) (node (lf 16711885001) (lf 15570108430) (lf 16711885001) (lf 16711885001)) (lf 3178765) (lf 6862963501421172195358)) (node (node (lf 12685107373) (lf 909804095508938760) (lf 12685107373) (lf 12685107373)) (node (lf 2105567) (lf 1126035154961088532) (lf 2105567) (lf 2105567)) (lf 3342661) (lf 7896134300734210031662)))) (node (node (node (node (lf 1812062219) (lf 9372026952319524274228) (lf 1812062219) (lf 1812062219)) (node (lf 17114325175) (lf 137447140917256) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 1044919782925025306) (lf 16443547845) (lf 16443547845)) (lf 3277139)) (node (node (lf 10404368998033204142090) (lf 10805583892) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 58829979623499) (lf 1098955282677137420) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905641074869) (lf 13153894438) (lf 136905641074869) (lf 136905641074869)) (lf 837753098071392280)) (node (node (lf 57727112241189) (lf 10804936724) (lf 57727112241189) (lf 57727112241189)) (node (lf 133055538430163) (lf 10334978062) (lf 133055538430163) (lf 133055538430163)) (node (lf 114852675792889672658288700) (lf 16375513158) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043492068447412797464)) (node (node (lf 1499191) (lf 1098986072023400516) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 4697931796) (lf 138003407790235) (lf 138003407790235)) (lf 3277083) (lf 8855364983772758523934))) (node (node (node (lf 112160656195725) (lf 9298239977124063477814) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515697) (lf 11006148616) (lf 1515697) (lf 1515697)) (node (lf 128108474212521) (lf 8560235090792355086362) (lf 128108474212521) (lf 128108474212521)) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 17247551496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1679437) (lf 9395552268) (lf 1679437) (lf 1679437)) (node (lf 1684415537923153974) (lf 1098986069003108402) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 981871586225709086)) (node (node (lf 1523884) (lf 945844442769276954) (lf 1523884) (lf 1523884)) (node (lf 990910679573217476) (lf 107756703334414) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105473) (lf 134154512400466) (lf 2105473) (lf 2105473)) (lf 9297870667660967264284)) (node (node (lf 16711622839) (lf 1157552661139882058) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1044942872669356052) (lf 14832853149) (lf 14832853149)) (lf 3326247) (lf 8855256902879259574312))) (node (node (node (lf 9346855575561) (lf 8855392028460266979400) (lf 9346855575561) (lf 9346855575561)) (node (lf 1459212463857246274) (lf 1044942872669356040) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 7584178223) (lf 1044925280483065892) (lf 7584178223) (lf 7584178223)) (lf 3408241)) (node (node (lf 1318945) (lf 1157540562351046668) (lf 1318945) (lf 1318945)) (node (lf 5302214671) (lf 9076680866765797359628) (lf 5302214671) (lf 5302214671)) (node (lf 9150697582724241866934) (lf 1098993765584617522) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 954865381221621818)) (node (node (lf 3288702993) (lf 10805100582) (lf 3288702993) (lf 3288702993)) (node (lf 8120901719) (lf 573454) (lf 8120901719) (lf 8120901719)) (lf 3285391) (lf 9371783744745506291740)) (node (node (lf 1126004373065261210) (lf 1157562558757945448) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038159) (lf 1107996566926999572) (lf 14967038159) (lf 14967038159)) (lf 3522875) (lf 9371765739143089799212))) (node (node (node (lf 1761439) (lf 9298239990318203011150) (lf 1761439) (lf 1761439)) (node (lf 57729259987013) (lf 16375513096) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577896691) (lf 9224281854147646013476) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 99517413531813) (lf 111061479538702) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027448465) (lf 9076897039547911536652) (lf 14027448465) (lf 14027448465)) (node (lf 68727732002907) (lf 8560235113882099269700) (lf 68727732002907) (lf 68727732002907)) (lf 8043492064049366286352)) (node (node (lf 1378133375302656034) (lf 141301337702450) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 51133398212635) (lf 16778215438) (lf 51133398212635) (lf 51133398212635)) (lf 3244303) (lf 7379481342685233922078)) (node (node (lf 12685058205) (lf 90162369511432) (lf 12685058205) (lf 12685058205)) (node (lf 1810593) (lf 738675005982015514) (lf 1810593) (lf 1810593)) (lf 3260743) (lf 9298086850338686091310))))) (node (node (node (node (node (lf 22541666230281) (lf 9371927869829187059758) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228341791) (lf 84664140333064) (lf 4228341791) (lf 4228341791)) (node (lf 1712289) (lf 9076536759274302636058) (lf 1712289) (lf 1712289)) (lf 3195211)) (node (node (lf 10330573028833030774792) (lf 9372026969911710318676) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 99135754527527676485861384) (lf 76969169502220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846315731) (lf 127554355527716) (lf 16846315731) (lf 16846315731)) (lf 3416479)) (node (node (lf 125355869667493) (lf 127554154201102) (lf 125355869667493) (lf 125355869667493)) (node (lf 50033618231379) (lf 111055640625166) (lf 50033618231379) (lf 50033618231379)) (node (lf 13946306040904549089338) (lf 134153572876356) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 9371765723749927010320)) (node (node (lf 64324987412501) (lf 141303619682354) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072629275) (lf 882790193923571732) (lf 67626072629275) (lf 67626072629275)) (lf 3178773) (lf 8043600158137004769310))) (node (node (node (lf 42332338626571) (lf 9371846809433940754486) (lf 42332338626571) (lf 42332338626571)) (node (lf 1056817) (lf 1044919782924828680) (lf 1056817) (lf 1056817)) (node (lf 16510681319) (lf 7748515301152875118618) (lf 16510681319) (lf 16510681319)) (lf 3408215)) (node (node (lf 981886983952629915) (lf 17247141896) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 58829979607051) (lf 693631313126834188) (lf 58829979607051) (lf 58829979607051)) (node (lf 9298276040563618513076) (lf 14093533222) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 810733699330375708)) (node (node (lf 128104984289445) (lf 115459526115348) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327135158341) (lf 882795691481792526) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609204125884) (lf 115462277578826) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9371864807339775852568)) (node (node (lf 16577405111) (lf 127554154201158) (lf 16577405111) (lf 16577405111)) (node (lf 6241869901) (lf 107756703334420) (lf 6241869901) (lf 6241869901)) (lf 3522847) (lf 8855419026968287068190))) (node (node (node (lf 25840603766799) (lf 8043681238323460374586) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105505) (lf 311304) (lf 2105505) (lf 2105505)) (node (lf 9150666052579048063176) (lf 9003056027753991962650) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260771)) (node (node (lf 990895282853224588) (lf 2105352) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912724082885) (lf 945832893065084940) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204444672183) (lf 127550328717362) (lf 140204444672183) (lf 140204444672183)) (lf 837764093187670060)) (node (node (lf 11879686309) (lf 1157562553523453978) (lf 11879686309) (lf 11879686309)) (node (lf 65426915254343) (lf 409614) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105599) (lf 9224480049914646020200) (lf 2105599) (lf 2105599)) (lf 6641611578635998052380)) (node (node (lf 1531963) (lf 1044950573076250706) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 111055641034772) (lf 1826911) (lf 1826911)) (lf 3391789) (lf 7822320299542938452008))) (node (node (node (lf 82209907429036952849055752) (lf 9372062992111659581512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1026937276964864197) (lf 135247849635848) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523702319) (lf 11006263332) (lf 8523702319) (lf 8523702319)) (lf 3342709)) (node (node (lf 1319071) (lf 10804690958) (lf 1319071) (lf 1319071)) (node (lf 14899871951) (lf 1107962482066505740) (lf 14899871951) (lf 14899871951)) (node (lf 113643749955258445950812216) (lf 16375513138) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144027563506122787)) (node (node (lf 11879702701) (lf 141301337702438) (lf 11879702701) (lf 11879702701)) (node (lf 5973286937) (lf 1044946171204288526) (lf 5973286937) (lf 5973286937)) (lf 3416479) (lf 8855419025868775440412)) (node (node (lf 4094074925) (lf 16778535034) (lf 4094074925) (lf 4094074925)) (node (lf 761945) (lf 15570108436) (lf 761945) (lf 761945)) (lf 3506497) (lf 7600878309163263246382)))) (node (node (node (node (lf 1188972293469110281) (lf 9372062977818008420398) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 4228243487) (lf 4697784328) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 84667093270554) (lf 1892581) (lf 1892581)) (lf 3391821)) (node (node (lf 32437673631771) (lf 9372062999808240975958) (lf 32437673631771) (lf 32437673631771)) (node (lf 118761216090308) (lf 1044912086343335948) (lf 118761216090308) (lf 118761216090308)) (node (lf 66528305913909) (lf 137449960325156) (lf 66528305913909) (lf 66528305913909)) (lf 3359103)) (node (node (lf 1324083581899038754) (lf 141303753916430) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1522266157846519874) (lf 134148203380750) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1144052860663513306) (lf 1044946171204288582) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 9150512881256066826256)) (node (node (lf 134702859460773) (lf 945863684692525124) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003542139083) (lf 10334978068) (lf 138003542139083) (lf 138003542139083)) (lf 3326229) (lf 8043618172535514284062))) (node (node (node (lf 42333143965709) (lf 9150512902146787754038) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564849) (lf 1125984577425457160) (lf 1564849) (lf 1564849)) (node (lf 62129453998121) (lf 1044919782925189146) (lf 62129453998121) (lf 62129453998121)) (lf 3490139)) (node (node (lf 15944730714125) (lf 90170758299656) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 738667307253137420) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9298276040562678857908) (lf 16509747238) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 954848888547205148)) (node (node (lf 127555161366692) (lf 134151224066068) (lf 127555161366692) (lf 127555161366692)) (node (lf 102762974726248130400632852) (lf 11006148622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457138711704186634616894) (lf 134153975529546) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 6715326497336932417564)) (node (node (lf 8120639543) (lf 134151224066118) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 127550328553492) (lf 8389369941) (lf 8389369941)) (lf 3309861) (lf 7379481348182792060968))) (node (node (node (lf 43433863536651) (lf 8043735281518988918842) (lf 43433863536651) (lf 43433863536651)) (node (lf 614467) (lf 111055640870920) (lf 614467) (lf 614467)) (node (lf 9150666052579047833768) (lf 137449289236506) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309929)) (node (node (lf 52231030431771) (lf 725164211797442572) (lf 52231030431771) (lf 52231030431771)) (node (lf 990906280989769924) (lf 1125976880844259340) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140204310323415) (lf 137447141326898) (lf 140204310323415) (lf 140204310323415)) (lf 837768491234181172)) (node (node (lf 12684992653) (lf 945846092506480676) (lf 12684992653) (lf 12684992653)) (node (lf 12618104422856315822150) (lf 945863679390810126) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3162371) (lf 8855247889082935050268)) (node (node (lf 67623924949019) (lf 1098993768604794962) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376054863) (lf 134148203790356) (lf 6376054863) (lf 6376054863)) (lf 3195187) (lf 9371864816135868874792))) (node (node (node (lf 29139004497941) (lf 8855401038958056620110) (lf 29139004497941) (lf 29139004497941)) (node (lf 125358554316997) (lf 1126010965704917000) (lf 125358554316997) (lf 125358554316997)) (node (lf 1648379043382935598) (lf 9224254832549881741348) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3375481)) (node (node (lf 303139) (lf 17247289358) (lf 303139) (lf 303139)) (node (lf 7583965261) (lf 8560235083095773691916) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554777) (lf 1044942872669372484) (lf 136905775554777) (lf 136905775554777)) (lf 1144052852273938499)) (node (node (lf 11879686313) (lf 2105382) (lf 11879686313) (lf 11879686313)) (node (lf 16711885015) (lf 1044950569250865166) (lf 16711885015) (lf 16711885015)) (lf 3547567) (lf 9372026939125384740892)) (node (node (lf 8389107757) (lf 1126035157578367094) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 16509747220) (lf 1827037) (lf 1827037)) (lf 3195205) (lf 7600959373956556062766)))) (node (node (node (node (lf 1006739467) (lf 7822320306140008218676) (lf 1006739467) (lf 1006739467)) (node (lf 12819325087) (lf 163848) (lf 12819325087) (lf 12819325087)) (node (lf 16443580645) (lf 882790193923768346) (lf 16443580645) (lf 16443580645)) (lf 3162451)) (node (node (lf 50031738724379) (lf 9372081028500401651824) (lf 50031738724379) (lf 50031738724379)) (node (lf 1044953874766045380) (lf 882782497342128140) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 139104664576213) (lf 107756837699622) (lf 139104664576213) (lf 139104664576213)) (lf 3539327)) (node (node (lf 26940786663461) (lf 90170758299668) (lf 26940786663461) (lf 26940786663461)) (node (lf 1089990970954121427) (lf 84667093172238) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144052310303523002) (lf 1126015363751493702) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 6862891440528599253016)) (node (node (lf 134152768102564) (lf 13154656324) (lf 134152768102564) (lf 134152768102564)) (node (lf 138003407855819) (lf 945846087204503572) (lf 138003407855819) (lf 138003407855819)) (lf 3490073) (lf 9371783745845017919518))) (node (node (node (lf 112711552868493) (lf 9150566945342316298294) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548465) (lf 909817289648668680) (lf 1548465) (lf 1548465)) (node (lf 132506789404873) (lf 1125984577425817626) (lf 132506789404873) (lf 132506789404873)) (lf 3440993)) (node (node (lf 33537050976269) (lf 8657453064) (lf 33537050976269) (lf 33537050976269)) (node (lf 13826097355) (lf 882782497342275596) (lf 13826097355) (lf 13826097355)) (node (lf 66528440148023) (lf 945863679390810162) (lf 66528440148023) (lf 66528440148023)) (lf 1134992876326379548)) (node (node (lf 12550791341) (lf 141297579245594) (lf 12550791341) (lf 12550791341)) (node (lf 134704470319301) (lf 111055640772622) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445881521099733975230) (lf 9224480033421971603530) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043492070646436053020)) (node (node (lf 8120639529) (lf 137449758998598) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 137447141163028) (lf 8389369885) (lf 8389369885)) (lf 3227943) (lf 7379508369780556333096))) (node (node (node (lf 9961593105863934074890) (lf 9371927876426256826426) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11953868503918762827842) (lf 134148203626504) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8255266891) (lf 882795691481808932) (lf 8255266891) (lf 8255266891)) (lf 3285391)) (node (node (lf 12819095707) (lf 88520081850380) (lf 12819095707) (lf 12819095707)) (node (lf 44535523139655) (lf 8560172032700990390284) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372063017957968363734) (lf 1107996566926999602) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1116992771199623222)) (node (node (lf 3154436111) (lf 10804936742) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568621101266) (lf 1107993268392067086) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3227907) (lf 8855274910680699322396)) (node (node (lf 12819325083) (lf 17248878696) (lf 12819325083) (lf 12819325083)) (node (lf 14967070935) (lf 1044946171204288532) (lf 14967070935) (lf 14967070935)) (lf 3424565) (lf 9150548923247225389096))) (node (node (node (lf 1243022086335823893) (lf 9298140911126400680014) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1468220762355195970) (lf 1108000964973576200) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13577380161131920359472) (lf 8560199067492894195748) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506553)) (node (node (lf 1315075283132653602) (lf 10805100558) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 7583965201) (lf 134149814779916) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 9002920942854914785348) (lf 2056315) (lf 2056315)) (lf 6862900443329807499280)) (node (node (lf 32439284441139) (lf 17247551538) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564270233) (lf 1108013059601661966) (lf 14564270233) (lf 14564270233)) (lf 3244301) (lf 8043555122140730982430)) (node (node (lf 12685107357) (lf 9395339272) (lf 12685107357) (lf 12685107357)) (node (lf 1826977) (lf 738675003834531866) (lf 1826977) (lf 1826977)) (lf 3162439) (lf 8043708253324154880046)))) (node (node (node (node (lf 5033287691) (lf 9372080995515052818484) (lf 5033287691) (lf 5033287691)) (node (lf 12819226783) (lf 738675003700232200) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 10335174682) (lf 16443547813) (lf 16443547813)) (lf 3293523)) (node (node (lf 10404369013426366930954) (lf 141296639508488) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 50032947060747) (lf 1107962482066096140) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104664461525) (lf 1126007667169984550) (lf 139104664461525) (lf 139104664461525)) (lf 1134990677303123992)) (node (node (lf 57727649128487) (lf 17247387668) (lf 57727649128487) (lf 57727649128487)) (node (lf 133055538446547) (lf 1098962979258581006) (lf 133055538446547) (lf 133055538446547)) (node (lf 14020102025499227422780) (lf 16509747270) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 6641584554839210524696)) (node (node (lf 31339772796967) (lf 111061479538758) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 115454224154644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773) (lf 9150512888952648220702))) (node (node (node (lf 112161729937549) (lf 9372026953419035902006) (lf 112161729937549) (lf 112161729937549)) (node (lf 1515681) (lf 1098968476816801800) (lf 1515681) (lf 1515681)) (node (lf 136905372803273) (lf 115459056353306) (lf 136905372803273) (lf 136905372803273)) (lf 3539297)) (node (node (lf 846764701413228684) (lf 111061479538696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 42336231399437) (lf 1107962482066243596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1684412239320891446) (lf 1107993268392067122) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 900812289283219496)) (node (node (lf 1523886) (lf 1044923634571608090) (lf 1523886) (lf 1523886)) (node (lf 1098999269854716114) (lf 4698030094) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1056895) (lf 135254024044626) (lf 1056895) (lf 1056895)) (lf 9371657643955939688476)) (node (node (lf 12416622761) (lf 17248632906) (lf 12416622761) (lf 12416622761)) (node (lf 14832804045) (lf 13153894420) (lf 14832804045) (lf 14832804045)) (lf 3375401) (lf 9150404808059149271080))) (node (node (node (lf 26939175854093) (lf 8855401035659521736776) (lf 26939175854093) (lf 26939175854093)) (node (lf 117111747322053) (lf 13153894408) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523751503) (lf 11006165028) (lf 8523751503) (lf 8523751503)) (lf 3441009)) (node (node (lf 270367) (lf 1044923633632083980) (lf 270367) (lf 270367)) (node (lf 6375989319) (lf 9224254819355742208012) (lf 6375989319) (lf 6375989319)) (node (lf 9372063017957162926262) (lf 15570108466) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1116994970222878778)) (node (node (lf 7583703085) (lf 17247551526) (lf 7583703085) (lf 7583703085)) (node (lf 5973401625) (lf 134148203790350) (lf 5973401625) (lf 5973401625)) (lf 3293443) (lf 7822320292945868685340)) (node (node (lf 4094124085) (lf 16375881844) (lf 4094124085) (lf 4094124085)) (node (lf 17114587351) (lf 1044950569250865172) (lf 17114587351) (lf 17114587351)) (lf 3350935) (lf 8043618180232095678508))) (node (node (node (lf 1761463) (lf 9372026966613175435342) (lf 1761463) (lf 1761463)) (node (lf 40136939708425) (lf 16509747208) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846332147) (lf 8560235096289913225252) (lf 16846332147) (lf 16846332147)) (lf 3244411)) (node (node (lf 125905692598437) (lf 111059332055054) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027432137) (lf 9224470992137856385036) (lf 14027432137) (lf 14027432137)) (node (lf 68727732002875) (lf 115461874925636) (lf 68727732002875) (lf 68727732002875)) (lf 6715398548333900709904)) (node (node (lf 1378133375436873762) (lf 127554154201138) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232909905947) (lf 1108019656671526926) (lf 52232909905947) (lf 52232909905947)) (lf 3440913) (lf 7600842271570151194654)) (node (node (lf 16980091061) (lf 3355557896) (lf 16980091061) (lf 16980091061)) (node (lf 1777873) (lf 7453223280784909303834) (lf 1777873) (lf 1777873)) (lf 3293511) (lf 9371873826633658515502))))))
set_option maxRecDepth 524288 in
private def p21204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36960c480fa9b47151c1f084089b4305bc07e812a9b2f0bfc6cb4d9f87ea0b9a061c0e9018518ce1f6852f0d1e18ca6cec47f0829365e12f828e8f330bec1ec8d970f321024159837104dd11ee2a6847a9b2f0ee41dd826e8bc7178c114479985f60b923bec799009601243be47998f32011c3f744db89b6104c26f4d938ade18fa6b4c5690ce518ee1f6859f0d0e18d2309c6870c4515b62b6863b07d917261d98145058a172431e86128d1f1a443474d67990a0e0c63e459b8cd6166a6b2c41904d9255622284f492a7254c4aa82488baf19d42eb491b890610520c9c0fd03f6064a48cc9191236092230dc40b0c3515f6335857c8bb31a442ec49eb8d0e167a4ecc61b13a319ac33f49bf829a00ea4d8c41f0829266e36a810e9323190c206487d8a9a15242a3888308c221f201bc405048e091401b8068928b12146cb45ff8c6217fa4a1c7470b6520e62a6854b1071247e1588d7104e915962b285bc921b16f413c88cb8aca1802464c2510c3d15ee33e857a913303c46c9811291130934078854d0a96111c224827b022a09d408788858bfe18c42dd48418506232a41ec55b000920ee2a6854b085e10c441d483784a220da41cc42f0862222a41bc34b0c3f09e418786098bf219f430c440b8cd61822062c5490a8e0314289850f08fe120c243840a8ac309742a8c5ed0aa2153e2a78004881727340e3840b0c3e15842e989e5130a155607889428817155420589848aab09440e38233048206ac07889e5106e0c2c4f0832b123e15342a4817f0b9e155433484c1097e122c6c18459107920de420854b0a8e20dc2598838908315342a5824504660c1c42084b3107611840ac87ea9083151c20083fb067e20c22d8c5650b610c36128830c905b35bc30b40c5818a26122c3c0191acd05e60028d6901f504de33d8586818b03141bc85490a8e05e42098511038e04dc40689cc903f0064057809e901f11ac230882c901b104c20780f10a961524128880d061e0c341a18321094a203c0bf85cf0aaa16d4486881b81e226fa407c54b0a8e06740d284db13d520361288413081e03c42a585490a8e186430f85550ac217e42e9817f02fa06740d28181094e27ac21284db136227641a18277050623222e8c34b1b351576128848d091605f46bb830c891f18c430f413787f60fd41d08233139a094420783790a9a152c2a38245026e17442e9855d0ac2191c30f830d064e3594406848f112a11740ac880e891f203424485490a8e090411d848f0916065440f480d891215342a4824104761164232880d091e122c0ca881a901b0c842a6854b10f60acc137899a826f08cc0e3837901e215342a585490a8e09140be8d89026e21044428893113211840ac880c910b094424786da8a1b1434206484184a2124436dc40d061a1436323817b8cae187209bc1810a96151c0bd850d08ba1b6c09b880e8db712242a4854708020fec247848d067e2222286c54d0a9615242a38895091a225a0bdc4890a9a152420083fb08b2119c0bd848f091a0cfc442417b830215342a58809026f04dc085895082f303140bc847f090614340bd89cc8db3056409f46d78a9a152c2a388431076117c417417b93c2102c1198241035603c41bc817b0aba16e409f8153022505ee128854b0a92174430e817b10820c3236ac40d0b6a19f4321440b834a27920bcc0c506f2152c2a485470a22071c20a8179033a069426c89e482f315342a585490a8e0904119840b1b3a06ac4a2824b04a21b5436b86d90db62644230841d02f212344e84d9d81e2152c2a384d70686366c4d2824d1b05366e128830f02fe35de30f86310ba5102e078854b0a8e102c0bf85d30ac2187c4e6830f1aee0d0c26b4d7781e205fc2e985610c3e102c18789e5069626b24dfc157022525160788d82818b0de42a48547090e0e5c28881c7018a365c4c28d53137e11546bb8d99128935de0108d770562366416c89b49b3303c40d28d83881a360c0bf4d978a96151c6cac35509ad03164c28487072e15242a380c50a21210624784911081364e2da85550b9e05fa6c7c40f0a9a152c2028401051e1142062c37901893636057807a82f303c40bc81131b1735542e74d7f82f6173c2aa85b50221250e0d2817e8ea3191c20640c5818a26fa3a7c5cd0e8f19ec2d440c5881e071c078854d0a8e0fec12382410476093c22a8d8d1b160af44a18d8f1afe031447182bf133609bc19b89e1125a0654057818702161d3c3a8813708c21d1a6bfc3fb048e08ec0a68d7e9b1f103c4a88d8f13c236466c48d830819363e2a58549048208ec0c884a69b1b00844a14d8b849e03c41574d89830a05f22bac67b0ae9361e0c38d85881a05f46c1c6471b03195c2e84d7f818601026bec4b9101d35ee25b88809af335d4158460b85621566318860a855f0abc30485590aaf155c0024d7781e235d66ad86089ae709e46b8cd5d0c0d35be33d85ec9adb093c2064d619ac216d2403c40d0c92157e2b0855f00092016127854d0a8e2014403845f056135ae0028d698b5219ec2a74d67815e00d26b2c0f10819358e13c85f91ac315542a9c5530009357e3218d5d8cfa17e26adc5591ab3191420647e58a9615243f287fb091a1ff243ac87908c221d26abc66b0c89355633e85b49aa7093412789a09aa303c40894d4f81e605ea184c2510611) (ReplayFast.packedGroup 6 0x340cd85670d0a152444b81f1076e152c44a853d03d61484228881c80871084136400d8336159c2a3854d087a122400683610a8e15340cd8567052e0b04443400d8a9a151c14b8887080a0914123804b00da1c4c3078549112e0edc20083fb001a0d04129825f008600bc17882c4887b15342a3819b0ace1a142a4889703e20edc29e8520801b151c2a6824704821004045872900de20742028245009601b43898865001a15ac07e802d0fc50d8643285470a9a10141228247009601b438984010482022c45380090e510a5e2a3854d080a0914123804b00da1c4c311859f0a92225c1db80e10a9622541fd848b06c210f43918331005e094c14b443d8a9a151c2008247048201c421e456b8a8e15342028245048e012c03687130802090444f8009087b022c39442c18a8e15342028245048e012c03687130336159c307859f0a92225c0f883b701c20fec1fa843d04a6097c021802f05e202ec46982c1011a031414c88e5074a1f3a14bc2d30085066e2a485470a9a225c0f880e10096152c44a853d080a10041fd8247048a1644338856b103a36d439483690372021c042807100da221c389800700121f64432819b01ea03f43f1802d0b260a5c2c083408b270574129825f00860bc42e4419b8a7a0914120823b033604d42c0c489085213aa2b5c5470a96153444a85910ad636d4394456b836603841b4806f01090ece33085c285d7053408342df8cea164a0adc5e50451012e2e385470a9a1c4c6da87290096219400488a3117a15342a3840507ea0b9c170887e80971004202828f05d6367c2a3854d0e26152c44a8db50e520da407180230a92225c29e887f1022202c025815b11f2018c16f82d90b0224042b582cb0c72010c1d983ec9023091411981588fc3038c04480670fbb164c33a857e8f9f0e1c44842eb8a8e15342028245048e01ac389840107ea0bac17a82f110fe219402182e505960a3a31dc63b01751d8e31e85968e4707c405e41eb891a07aa383c54d0a8e1c1c21587228e0f15342a3870710c918de2c986750c6d1a4616c88808b471a442d146698cfa19a23a9c0ef01e62522393c0f11afd15a64c289e5048208cc2b4472388621f62386c41f02111c1e21687cc8d1320442318882801b15342a5833d0a8e225439487d910ca10c400688c48b0b077409f40438a8e08ec0218951048224b434489848adf15bc2c246898322060c40c46739abe1032021c54700861c342e3c405048a091c035404380b620d42a5854710d61534434840107f6091c120823b008610b43e785c701fa2064063876301161c9c037892c8cbb0914320c2410265171e2a385c70e1a0fec123823b0fc2238c016865c8087151c1fd824704761904021865d818e1d8a320c547080a1004123824504821f3c036808b0e1a1c9c00388c68c2315242a381a513e2181628881db0189171e2028247048a01b2021c5470b8e20642028247048a03f43f0806d00861c322e3c9d70836152c2a3886b0a9221b41208233030212344f084a7130a11f44f2856992de06ac257c1a5028912a6320840c88a3090411d84890335010e0568141005a010c471433d88a2103c22742f38cc218120f7c4af082212a20a2c54d0a96151c29e840107f620fc421833d104e0bcc1b2842b0c2219cc34487dd02be11dc32f85690c0605143a98286828b051401185471b6a1c8c19e8827080a091c122800900da1c1a0a2c5470a9a20fc19e882705e6152c421842b0a92211434487dd0a7a057c23b865d0ace171c33989e1091a204c0f78241047605143e0c0f503351a262a386730a9a20fc2a58843067a209c2158549108a090411d8689091a204c4eb819b0a9a152c08080fd08a11d4e12983408b8b15bc2e2468993c219ce2a3854d107e152c421833d104e10ac1b282f30a7a122434487dd02be11dc32f85690ce613ac0dc8db50e451a2634484170a9615242a6833d088e104c2538451048208ec6dd46118a92151c422854b108620c4245833d0d1218444f046898a8e153441f833d104e152c421842b13ad18462a6854b0a92105c2528413088d0cf62028401052a10a421e82530a8e153441f833d10520bbc2a488450766152c421853d048208ec3a98023058a183c30885670ad619743448477044a057c0b185210fba1f04244848d1b7920d60a6803e8ea7151c19e8829080a091c122806d0ea61c1a21ec401080a0a3a19ec54d0a96101420083fb067a10f412f82971b1e112420b8340887b15242a388450a96210c418848b0a9a20fc19e87c1085a275c4f0841710690cf62028401067a10a414a433d9b6627844eb843d067a20d62a3854b0a9210041fa84a508fa12044f289cd135a0d5c1a58834867b275c21e843b1b66278420083fb04be0cf46e2c481082936ce2a3854b10861524422840107f61224245883104be0d023a9c54711c600bc6d987529b8735bc2fb41eb83d614826e0c6870d090ebe2458361075e13ac197c32f0c2619c26dfc5af0be718c42f94dbd902603f40cd45998ade16626ddc0fd032136e612c85ed881a17b46dbc67b0c8136d620082470482022a6d9c3fb048e08ec0634db1847608cc06281dc9b4f121c6d34daf849e007c1564dad85b226e26d5c30f0ab7001430e86570ab515c633d85709b531b540894da78a92151c287839b0189232e2de88cb04ed)) (q (ReplayFast.packedGroup 6 0x914320873e8f3f055c4b947118f42011c388470f8f3e011c38747db8a96151c3ed8d7b02891f6e25984b9105d1cfe122823302b21cfa3aec7f30fc517463ae85d08e7f1f6c068840507ea1cfc3f58973084a0b9c3da87b312d51fae39f87db027e17ec068854d0a9615242a3840507ea369c6d882e70fee354c3f487ff0f661ff43fc87eb084a0cf44da89f1138609ec22c84f9003e247a3f5c0d10fd2354c2fd8da70a96151c21389a913ba26f422c84f9003e0ac4303867d0bf216d413c881b0edf0d0c0ce84da8e7f1f6c09f80d10fd6257c4b9824d084a1ed439f827b04ea17e433e86070c8625643e780f30edd1f6e3ed84b101a210141fa824104661fec17387b503561fd23fdc7db096204fc2fd80d1080a0fd41208233035636c417387f50fd21fde1cc82ba8feb1f9c2a585470ffe12d43fd47db827e03442a6854b0fb60cf413d87eb12be1ed44ac824d04ea03cc2fc867d0c0e190c3e7876f83b61dbc4ba47cf81a2104c2a48547047608cc0ee89370a1e1f3c00e837912c6115415847f3896620ba3f7c14d05a51fae0ab80d08fb712c421347cf8bf6104c2a485470f770e5c287466d8cae19b207dc0ef01f51a0632b86808ebb12e43ae47b38a9a152c3d887fb085a1fe23b6c39d018919763e788728bf7151c2a587eb0f760d0c26d819d046609140ac813f038e10943f7865d0f6617ec3b6896a8f671fac212865d0fde1ecc06847bb81a208cc1228159027e104c2a485470f76143c0ed83791b62257c4b387b511911eee0688233048a1fac0ac83f5080a0b9c21285490a8e1fbc32e87db0bf626a44ee89c9049a0b843ff87bb0ff917ee2a585fa8fb7034421287b382ae1cfe119824502b20fd420282e70a9a152c4b587b50fb61c1c39f84610f651cfe2a6854b0e7d1fae0688233048a05641fa840505ce09040d5840106ae152c2a48547027e071c3f584af0fe218bc34482e101e2055c14987ff0ff61ff44c489d309f2157440647eb81a208cc1228159027e076c3f58db10f691fc6119824502b20fd420282e708020d5c25782e10e151a264dc868913e118be31789728c2318444c547ef880a100414a47eb882615242a3850f03b60de46d8895f0fd625ca3dac2e112bd17ee2fd87bd0f6a10ac3d7462f92be0d2c4b345d18a96174431747eb906e259a3f4c2dd05c22682344c34b13a917462a585d110721a223e4c0f302fd18f612682748c5f1744430842d0f9116a607d840d1b6e16a2068c4130a92151c068851103b603144b74389871214bc317863d0d291f8e126890d1aa11f6e2a685470b85172612685c904f11f6633586548f5b15342a389c313a60b641c087ac8faf1f5c6d689c48faf27c44ea8947138a0e0c41b47d59aaa17ba3e9c52b0a0d1ece218887a8f5b21d43fb467f8a0e356c33f479781e6360a3b7c453081918ae16a82ba8bf715342a587b2895f08cc12081ab137226d44af84af12ed17262fd83d388a614ac335865508e503462a58547080a0fd4122823b0466244c47788f911e603c4126879d02b20b9c09f8453038e0774068890507a613541a185a78f2e136a26ac24d01e21dba1e9c37907020aec480435d8a9a1f4a068c08d027e12c444d84130a9a152c2a383050faa13543d6831f1202028416c85c90e160f4c06885a70bd618ac1a6835d11021fec230887a8e1715342a3870b0fe91f562a5854706aa136a3e9c899101e05123cec79d12251f460a98898801b152c2a3800d111e10ac43147cf905612d443847298a9a152c44584b5106517462a68728809726044d489db009617444e447298faa20e442f47078a96151c00687070e5210bc43347bf8a0e276418747bd885a10bc3f947b390121ecc21887f08f7713e430f47ad88260e6418f479d846609040d588ef121e23cc257c52b095d1e5e0ce8d828ce317e4338477f849a358a3b7c50d061d1d762a6854b0eba20ec411842d10491db644c89808ebb15342a587bd0f7e10ac3dd46d58daa044239fc7d10fa610ac3e247298a96151c38387da8e4714ac23942938a96151c14947138a9a152c3fd87f908561fba385c87308c221ba149c2930e1612d425987e88e17151c2a58293028a12dc40146538cfa194a373c241046606ac02581448d1310ac3eb4685834a25f2325c64b081919c61a18278887b140c280843c8cc318dc43c84fb10ed1916207826a8c6f15242a38849109a13e4425462388d6118c006460f8c8a35b22f2c0f1133517262a685470f421e74230877e8b8f1b9c20645c38fde216c23088588b431df4385459f81c201c40da8088892f125c24f841485271fac6be880085230a441ff82928b2f0bfc1dd8408838715240e1849b09e5031e07480c68b2707c428f459189060b022c1c3ef07e60b421dac36d07ba0bec20440bd81ca00bc1da80bc8b0306e41b483ed0c6e02122b5c4830a21159e465811085e3121417841b7836e049229ec2cb0079148631e858288a310146cf406382ca0bdc031443d801a151c2a4840507ea091411982e702b21a221b0c6770c7a165c043c0e3010d0bc62a58547084a135a162c47d082e0b062128414852f1a2c0f5c63d0b41066e20e841480db01b43b6875d01321cfa036c06d0f2e024442b406d812e023c3d6404b92d6276c0d28980801b15342a383fb048e08ec025800d018e1dba006c5470a9a) (q (ReplayFast.packedGroup 6 0xc7c131841112e61e7c44440c5846609040d58112806f00dc06285fb12dd05fe1658150828b35742d540c588020fd41ab8037080a090411981ab02fe25dc4da895f034a03140a2864105c6098c36b845f09661ca20bfc037046609040d5840107ea0d5c202817f05ce0aec3b6897311de0b84131417f806e08cc27b8245052610f40ed86d8806f00dc4d640a181e2159a01bc451001a00dc4ba891305c2119201bc451001a05fc1628261080a0fec1fa8245048208cc1738159056e0aec09f813b006e0de41d181c7014216f408a819308a609d417086230bca23ba13ac54b0cc2259c477895912e203cc3f2887d0aba1c3a0bfc233048a05641fd840508a2098400680d10a9a152c2a38401048204fc37381c709aa04ec2088447089209ec095828f029a2614168826f064209d42fc867d0b9e18640bf84df06860c2c4b3890508cb055c2e8417f81e606740bf4451801a1e743f882e10c5e055c342411392ea262c4f881a50cfd012e0e38141027900364d6804b001a152c2a380d1090a3652025c00d009603442a585490a8e044c241856b0a1e136426b81c706f206741a1895912ce03cc6cd42478702187a089c3f5080a0b9c006824d00960914119897512b2259c0ac88ef08a60b8409f81c702260d0c30f837907020aec4b1411381e6152c2a385a6801b15242a38467001a044c24387ba8227044c025897483df0b8441b400d8226012c4ba846708a20aec1bc82b708020fd41ab824d009603442a6854b0a8e25ac4b989590c5e259c0f780f3061e187432b8647001a105423f897109ca10344458459111d0036123840d08ca00320f7c04b12d607bc4ac44678226012c149c40507ea0b8c12685490a8e1004120823312e6258c4ba845505b206ac4ac80f304c60d5c243850f06f20e6c20689370c92008430542638fb6152c2a3865c8227012c4b9852b0ad1012e2a485470526104402581130c0a26e2089c113009617ec4f44113849a012c149841101e2090411981ab0b6a369c4f88611028a19fc1318343022619f4321840d08ca119c3f1426380960a4c6d389dd08220914120831f06360e641318db1096a04f407f812c8cff05142a6854b080a0fd417189c5101e36b43ae45b58cfe16d432080c48b6b012c2da467f809610f440885b50c6f076c09f45b58d121fc43ce443d818a1f5a025c04b13590d760ac813a80970a4c20880d10a96151c21e804a8227093407881128097091411986d906ba36c402583990c6d044e2fc85b504f2188c089443d89b2135c1a1819d049a03c4229867f087a09e233fc453049a03c4339467188a614ac33f463786ba10141fa82e705750d764d6829306ba104426ac54b0a8e034426b807f09b110f63118da886bb03c42298d53081a190c33e85f9046609040d5840507ea0b8c27b824506ba09e413a87db04f6276c0ac879d02ae1c4a1aec7e90f390a4e149835d01a2105424189e886bb26b412282330db20a4c068835d128a0984078854b0a8e071c229845105760de433082e1120a23cc6c1871109a90d7621e829306ba26e42fdc0c503b615aa1aec5fb06b915ae2a485470ad517ee21e829301a2251413080f10a96151c0e38db103b627144c58dad08aa19c221ec9ad052603444a2869107f60fd427b839f080a0b8c3738637087a17ea348c0d1128a098434886e78fd20b644804691838e114c330c0f10a96151c20686430cfa17e4383827902ae0d0c2d388f28bf715242a3866085270a4c2fd840507ea1a4417387f68d2308cc120829301a210540d584811b4e152c20283f505c61a444e2898b13e227744f68dad034a13944174691880a0fd417182931b4e034420a84af0902093407884530d22276c4e182d9081a190c33e85f9108209d2348c233048206ac2a585470a561b9c0a281a5130e25ec27286908bf736c41aec233048a1b62149c24504661b64025c245046605646d881db095e071c078829308a20aec1bc804b06ba0b843ce435d88a20904122879d02ae04cc3d9429388020fd41ab84af046609040d5840505c60a4c4c589f1034a0d72149c3fb07ea0e7c119824103561eb42958293028a188c2fd870a8ce3360c206819d0c86137c33e86708e2306741a184de8e0f152c2a385f90b6a09e43b78d5083df25cc079895f049a15242a3840107ea0d5c4b3862f04f217e433e85cf0c320c3c185837903de05f40e3843d0a2625d20f7c3210a9615240c081ef12e21394248888c8d0b0344227c8890836106422746418a92151c0ed876d0a2517ee1a586848ba30344444841101a2152c2a384d909ae06741a187e2889f03442a6854b080a1004122824102560a3c22745a981de16a2131c4050802098c14645bd81a215342a584050802113c2248419051d12d62e8870684c3093412889a4848f10142008261051903462fd80d1080a0fd4122823305ce056409f82470fd21ed43fb8db0848f08cc1228159027e0fd420282e70bf6104c32087a10fee076c6a984b5048e028403e831e896b10940688233048a056439f81150a92151c4c4879f12e6270c4f880f30ffe1ff40878453003e13e42de82b10bbe1832123c0d10466090421281ab048a05642a6854b0a8e091c20287f500d61c4438784b5101d1e8611982410c8210940d5824502b204fc1fa840505ce36c44af8973049a1f3c3ed8d728c83) (ReplayFast.packedGroup 6 0x130242ac36d00190ac616e82b083ab075409e484b909604fa426c14f0279212e09d816f03ea0662422c32d04b5210e109813e908303cc0788956907f195c12e482d857a097232bc82d061916ce08d810f0cae16ca0b6c16d08f520ee13e84330c7a17fc327483986d620d61ee82488e17093c6bc43eb87ce0fa41f584fb04121c2a297c355090a0c6a0e2c1c50a5d1d061018246886f11ec12384370c7e0fd238fc71f0f7201c43a0483385161132418c39705711e6609d82150279165e1dd83bf063905c6020803d02e201aa006c00d0b2d0ed600683b4881300343cc4249801a10220ccc00d0491065e0cc8235032d18ae1bc862a905f0af4415c2d5056d20a60e3813e904f20043d5482581221d6a411c0170abd207629c817c9033096c6df80e49027045408447778496201a319c3d5042218ca2f6c5ed04b91dd61cd80a48e571cac3bb80970ee9204618883a0901f0a7c403480d83b604f22f6c0ef0bd91b5607886d4901704840874809849e1b6a402cd6b0c61200e3e485cf1aaa206a400c855011e1daa3ffc57b00ad1ff63a380e48ff7008415847f59aea0aa201bc03702251db6193825a89771db425d47f38ea236046a747f182a604ea3f5c24d100d1fa61cc82b88fcb0b2c15b4273868609ca3edc487082912ee29584ba8faf047408747cf831203923a9c75302f91efe08e80f70f77250c08742af849e0aba33dc1150cf517ae2f582788c3f187c15d47b588a636e23d9c5ff0c791a062d780f68a0f1a0428347ad82ae043a3d0c01d0abd1e7e6e0844e8f3b03cc206476f87020c3a3b6c66d0ea11d760788d588b4f005c2d3445988b210323a9cd7706191cfe2d58d550221192613e86488e53370c31e46498c7a19242fb472384fa36e2389c16d07f51c4613d844a855b0b64156470f869609e2385c51d1b82178a383c1a502211b9e1a186d786420c6a348c39b0c991a2611b823d03291a1e46e88db049110d627284348d0b06946a7467f864e2e9233ec17307f519ee0c081088c1f069408881150c1e042233ac34b01f104a6094818d0e1919ce1a182788cd7145c28781f907e919960de82748af30b6c2bc863c8cc709f412c466182a6354232ec121022111461bc83430c990bce14382f308a1195e3a386308cab0cdc18d464d890e0c7a324cd6f04b115462a882588c1f06046a7440b855a102c307464786020fea30dc2b10c360c32321c5ff01f11906195830a8c7f11fc20b84148ae70e0c2b9463986420c3231ac1b9047518c608d80f68c5f19cc316c2d904f118a613d86288acf19b42b3462986423592311c2bd064209ba30fc379061d187620c84148c2306146a745118b7a1442305c27b064209b2304c11b0bc912fe25f84310221181e13e80f88c0b0a0c07c460389ca124a2fdc26b04de09ec19085f981f217ae304830a8bd3174c6a745e7830e353a2f0c42102150c0e181806a8bbf124c2eec4650b9917560c081028ba30b6c3bf45cb84f603e22e3c12301ed15ce158861b0ae5170624785ae8b7b080c1fa45b5830616722d3c05d0aae11e4019459f830a16766a785938e9e03ea2c7c47f0335163633484be8b17071c2b34585884209ba2c0c251000915e6156827b057a09aa2bbc47f136115ce1c1830e8ad71564158456985b609e22b3c4c1061e14a41bc85168ac709443df455d81e6361a2a6c0e30b010ebe2a083ae8a970d8c2cf45498a82164a297c54b12a90976125825c89d7150c27544e98a8613a205dc0e10175146e29f852e84af092c12b425b8496096a12cc24b04b1139e2a184e684ef150428d40f781de03da139c24d04e503e6126827681cb03bc07c406781ca019a23bc54508ed02260718088810b038c042451d8a82147228fc5410a3d0ab612782ac8557093c15542a9849e0aa2158c24f0561151e2f585dc8a7717ac2e540058bbe001229cc5df0ba914de2ef858e8a4f18c42c645258c6215e2291c6310ae513d633a862889e719d430144df8d0e18b226ac6570cc912d632b859c895f195c2c544798cd615da233c67d0c99119633d8662881b192420643ed8c7e0fb2228c63907d9113e31a83ec8453179c11440058ac600121c4c541079613e41d4838886170944185430f84a20c3a069c0df01a501960728064889303cc6c4417d81e605f2088c0f10221043e078810e84f3093413c40d581be0352031c0e500c510f60778da4880b0dc46cb4401837e3682035c0ed00d501a60768068818303a406040bf81d202fa1fdc54d08f1022e075808a87eb152429342f18a9613d2149c5470a7509d62a584f284c7151c29c42618a8e14da123c5490a4909162a48522848319d42e0423b84520fb46c985e8846717841144193845217ac2f440c5849a0d2c1234037881a355c32a400d801a00dc062835505e103164d680c5006e121c2a385490a1e0e5c6d384f70525044e2298722818b12bc01b840507ea091411d8233018a0b9c0ac87f70b0903460a9813e8143093405040c5880a0fd4171824d006e00340688245046605643ce87e9018a114c089819306860c5413c84150bf2106c33e87531321064e20283f505c608cc12081ab0f3a1fa400680d104c625cc3cf844e8227114c1198241035609342a4854702260d0c13c85f90cfa181c321819313861e7c00f87ff100a13e43fe41938a8e14ac2e3411381a2)))) (q (q (ReplayFast.packedGroup 6 0x56c16f82290a4200240f581930c4a1a3435e8093108208e41fe843707ea122425187a3076202f20aec0dd01fa023c0c581e302b60b7c281806f02ba022205ec071017a1544198443781fa023c27c80e70e3215243d54207880e090c221847a8013002417a808903bf02bc033418b81ce15142a187a708821ea20aec0e701fa023c07686fd0a0608e420383fd048600243cd815d0a8a15043d384370f55057607e850300de078c06e889081fb140c11f80ed01ce0374074823907fa090c39b86f5040e05743b583f5091203f424d84990e9a1d940ef81b100e60d8c44e848d0e8611043b3816502b60b7c2eb80890316002407a84450ec112360038161111e022207ec3fd047203a40ae876b07ea039c39b82070a06101c1218769091a11ec3b385190f2607840ef81c90e8a1d3407e8743085a25fa07ec23f048603f4096479381d203b437a816506d206e42a1848907ee037411881930cf2235a28cc0e902ba1dac1fe82390a2f21d412344e588fe145a246c3fd0472091c1fa847f0a2e09de1fb8231058a0a4a0aec0e701d21cdc10380ed0dea140c20381e50f261da413b842902ba0da40dc854101d208fc06e8239032619e42758489091a06543a642778a3206e41b488d30a26150407480ed0dea0fdc06e8407048608c423d876702ca064c33c827711aa13a213bc68d0a3213e413b84e513c62366241851491af222c46ac4b10525234e27c89e69093101c12183fa82bb05740b287450cfa1d9a3c9c51909f21e4c412c51313cd1e4e28c840307ee08fc118879304c209d423f85148f27039c07584c7098a020227cc3f7046213dc13184f88eb3039c074879301221d6238dc0e701d2209238bc0e701d203ac38b80910e351c7603180af01091c6604783b70f55140e07380e901d61c7404787188883101c121844108f513e607380e900da0ff411c84f7048e140c27c840704860fec428845f07fa08e427b82470a0613e44248827880e0fdc173450381ce03a428184fb104d13e607380e909f22096412879491a303b40748239048600f40a8462b918e180431e45ef8bde17c46ae817b0c7a18ac18648cf84420562466c16702a10ef61de80c28ab7156c18648cb807221aa19dc01d00090ce619c833b0491231e07880048ae700842b947b588aa007c3da48c583f60642453c2b905f20aea44cc3bb05a1119e23385aa9073025c0be47b5849e0b746bc46fb83061b6e07d85ed809605f22cbc2f9090e165c243864d10720c722c9c3290619158e12585ec8987109430e446b8456076442188768743094436d400180020ff41fb8593060a0e841cf80e901ce076c0514001880e0fdc1738000851f0d0c4644045808a005c00e88ce808b233400c88e880030adc15e80450b2603b40748001120e005c46f853d13260a3c12e832912510006000890888d335443e4844b82a620a2000c00101da03a429e801711c10a3e2f8817b0b260de418683291255000e0e3817c8003242400e82b7057a0004001899712820e744f387b50fba265a022c0450b260c1420183f701ce03ac0268045009f08fc11881aa809b0d5c0404045856e0af41628425008a18742c98379009a26744978329107d01362c9837910f6265a022c3790b2603b407483fd07ee0c1424183a3008a14f42088425080608fc07680e9080e090c14789bf02560fec2254045808a235c00b88f6808b0114468801711d9011607380e9008a071c0514045914e120c0008003098601144888469033a1f246c084530ea1011607680e7009a013c02286fa88d3120c07380eb122202041a188c908d211ac2b144c3914e039c07584c3113222f60ce8080914f235400b88f089871044212834309860c3c30c8d5d1aaa03e408788a384f604542264897912e268a44fc8c10506271a44dc8850c79164e4e5859311360074484489b8732250244bc3991271164e07680e701d2225c47e8017003a236449d89bf129a028c0e3897901da03a401d8141124a060c2c9817c912f039c0748021003e23a422a80a3038e23c400f801b119a03b407489bf11d6000400188e70306361244ac48508291fd6000800308ae1fd2448c085111f0b7c0ad488d83e21472408cd6f0e8e096c03980e48fbb0a1413e88ba80d30bf403442ad87720f5c408408788aa0ab2032c1b906d2021c3ee806481ab011c10780d4837706ec0b48132911706e42734889870a0c32322c2cb0c89221e2b8801287b30f64173488388420422440c14d027921fe43f82dd05c2330a43fcb3f05b22d02175c14d05d521f620d85908f33210c13142eb827604f43cc82ea90c70f0c431406982d601a243dc327107d21e61f782d29087088410c813e86e70dd41b980428437086c42148778a2621d628b847f07e906fe21081be90c71d04431824686e30dc415b487387ae09241b6836b008521be1da83dd00860dac12443718842161415c826b06e20f641dc82fb049121561eb885490db1e640ac42eb829a0bac433886d0215186e1c0861a8f3f1e7c28e41bf827a04ec083810b037e07cc437486d83e621b2438c1db015121be10a886d82d20662435c3c5018d06fe08581bf020d21a6142825890cf053417581bf0215219607980f11929218e0fc813c90c307cc09e485f87c20a4a222c4450269216e1cb864c90b304fc0fa813a90af080409e44c18a56) (ReplayFast.packedGroup 6 0x2ce22a88068163362c08840979b1a04dc2a740898a2a144c241885e810b151c346406f8462090c36c406d86d218d2033c3a90a020e2a032c41709da111a004c0e701d2029c004894080c71fd4157400981ce03ac1fb82310012018c14984cf09a20202031c4f904720ff443b89e6801313e411c83fd00120fd441283fd04720fd416f400980ca03a40318009013203b407380970de2212439c82f702ca1514075871509f2037424480670e7a0ea40f2851d0d1615b41b1835f06d21ccc39a873b093a04b4396806d03620faa033c23907fa091c23f806709421052033c0630012026404b80e901ce1cb40758715092e1ccc039892a80cb018c004809901d2039c04b80eb0e2a0fdc11c83fd04620f241e5873500da0a4c13184d3099a133c39784150a2a0fd424f84a10e661cb403981771239002607680e7080e090c03286f700120bdc1fd87908013101c12183fb00c6039c07480650e62002403680950d7621043c8855f08b10026031871700121d641b481b90162039c07480650e620eac27c83f701ba08e41fe823100ce15b433b868b052612c404284e680cf018c004875901ce03a4032873107561c5c1e4837f0f1a0da407380e90e620fdc11c83fd04620a4c13184b1099e133428a841507ea1284244849f0f02222c3c5806f065d002605880e700ca018c074808900ce00241e483cb0f1a04b403640b181ce01940748239080e0ff412185450a7e15043c8806d0f2a11ec13b83f480cf039c03280e900c61c5c1af83670f1a1e24096806d00ce039c3c88243046211840ac877a80cf101c12180668113039c07686f7080e090c17b82f50f221e24033c43f08f5002603180e701d2019439883ab01da1bdc38b80dd080e090c2b6844f07da1a2c4f586130ade1664033879108f6110421f87710f1205840da800880cf018c07380e900ca1cc404a83ab01da1bdc38b84f904720ff40b28067010b12241fa85490e35019e07380ed0dee03a439886bb108208e41fe888d0f2a0fd424c849b0f161e040d881e9001202f2032c06507fa08e428b806509f22092032c0e900c60244203824300ca0fec3ab406580c6024407480850e9203b437983cd0e2e0fdc11c83fd04620a4c13180650962120c3ac836900ce0ea43ad83f50912222c33785a301a9021612188ce80cf018c38b8369037203b407480910de60bdc2a283cd01ba08e41fe856d0cee139c24483f50a29019607380eb02b604b4040406380ce101c12180fd01d6019c392808910a60da40dc815d01d21d54076870901ce1e3c06e823907fa059417b806310020fd4032808503d207b405880b5102a1f7c3f0800708021f0a032c0eb0e4a03b438480e70f1e03a410880cb041e082c03680650fda208413b800703761f0a042c0cd05ee059411d822901661d8c04240cd82ca0332031c16506d206e40f88063019b033c06682290a421d8c38e406383e20edc17b816506d206e411d83ed019615bc03180af0a9902260ae806701d61c94074875501da1c24073878f09f2100c11f80dd04720ff40c58089036a06b40d887c310422054220815b10a201b417b83d503260fd413a81c5100212c442383b706ce18ca0c9c0eb0e4a03a43aa80e70f1e0374244849d0936213c40083b106c61e7a0aec067080e090c2a280fd87f62142044c0670326062c04480eb0e4a03a43aa80ed0e12039c3c784f901ba08e41fe82290bc61d8c6e0815d0f86001c2a5884f01fa0fd440081df876e15220aec0670326062c04484f902b9064e073878f01d20844105806d02b620820c5c0e900ce1d54073878f04720ff40f481f1102a10dc400415d81d61c94074875501da1c24073878f0806037411485e30ec637040ae8847038a03f4427836300e202120aec7630a420d9c00440fd8912126440083b70a390226076870902c205943e1844110a1019e27c80ed01ce0374074850301fa023c0f186fd00ce0f941f483e706c60d7c1b383690f461e943cd87a9011204b4036815d0316064c0b081650ee6081c3d3418b8806039c0da81b10ee61e1424e81c482bb100c11f80e70d2e1a3428d84b104ea122424c815c825b0fdc11884c50525022607380e9040a08243c3815b00d9019e07380fd011e03b437e81e30a0608fc06e80e9047204b43b9800702c206d40c5806d10921e9c2a282f703be08143c3815b0f5210b404487e100ce01bc2bf87851ad2090427581b709121f02044c1b502c2001c07380e90472090c011802d015e1cac04481510b2a03d41d981b683bf06d40b080070452123429081de8317140c0da80ed01ce023c37e8161000e078c06e8407048614fc104848d045202bc290806705ee07aa096c0e701fa023c07686fd0a0613e406e80e904720ff40c5812d044606b40dc81b10f0e1ea43c284410f4e0bdc0ad806d066212c426587a507a2146c34a856d0e3210de24d83f48663039c074808f02b601b407686fd05ee078c20180dd0386199438c87ab0a2612244f7851d0d1614b42b6415b87ee08c42638292825b03f404780e701d2056c10282090f0e01b409682df87ee08c416f412d87ee08fc11c83fd048608c412383f504ee04b414984d10aed0b7e14988d904c5056e07e808f01da039c37e84070486056c0b281eb87f61e9a0aec51d0f55056e07e808f01ce05743c2850301da1bf406e818b03c6)) (q (ReplayFast.packedGroup 6 0x3cc2af477388aa114c699477188a6314a3b5c45508a630ea3b4c453145d1d9e2298bf08ecb0c9c1d0427784620ff411c81dd04ed09d60c382748ec717cc0ae47618aca16c41f4436786520d9a3adc32904151d6602580fa8eaf21941b344c18ea219b42604755829a042a1d9c0f107651d3e27684d6894f13b4085815b8956056c25342939026044210cc2190525134e1e182d285d70bac0a684d28c3f069434a460381e2187a22cc32708b111962e684650c051606194815d0b0217d239cc0ef023a1ce23a6cd6f09951cbe010872e8e93053439488808e8b114c6a04743830e081a3a0c32d1b191cfe0c185508e7b2dd420b8b788e77346420b8d1c8e7335843d6473790ca201a002c865000902ce43280b28caf0e7415c43e9823a0fa2294c52908e100de229803688b3116432b473580322a32399c14102a61efa398c5bb02211cbe43287768e5b007459f456184961582395cbcf082e2f2a394c13b038e1f42392c8650fd51c8e195830c8c6b0b8459444a9837a0bc2151c2a3061d0d8607984a8816b0d8405a45798af218d238eccab082e32b231ac6351915021604281d08de71bcc69c45518aa22fb238dcd2d082e34ba043c60d010d1c6612687228e2f000c44047159566108456c44698aca14e4234470990ca158237ec41d15b117be2f785d08c27184c0c18bbe8b2f165c20e84191a851bde37b8d01083234ea37bc417083a33f237acc45082e312a379c4171a791bc603d802904b91b6e673841719bd1af65cc8421177d1aee00b8b10812f00640778189012d1a5e00c8004817f02fc0fb88568d2b16ec2e984688d1b107c559417382e611ea345c74f02f919de00c855e80ab15ec02a466f8ba605f2331c397057517be13e85ff0be617ba330c73f0c65040e099810287670ecc3254657830a184a262c185098912a60c284a88cab0e7415d4635882e321a319c18301c918be08d86258e7e039230fc01d100d185e15e882b0c79184e2d785d30db517be31e882f0cc5178e0c184c48bbb16ac2d68d551b021f5c225817c8baf09343d045d590ca10322e8c11d0b5e16ec1f4c0f707d21f5a2dacd510b47054c31b459d8ba616bc37d45998a7204542ea817c8b2f341420b8d068b2b16545e0841917d1165620b841d17790cee126833a8aff0de43a94579883e106c6a142df84fa0c9c16f4577822a1c1a2b7c27d0adb0ca416f45638c02188421b455b85c218f22a8c41717cd15362298c8e8a9704743e7454986520c9c5f64461864e1182221c3290886164c1bc82b9057a09742fa82af8b620aba254c751074612a22a3c183040d14ce0c3807881fb03f415c839305cd088e0dc82228a6317043e7452d84fe2112290cd5d0c59147613f863c8a330cb469e42e387de0fe4171451784fe1002288c09500f5140e194821087b31f9416580fd07b20ae201dc03b007e0f1406144f988aa192a181c03b06060102274c4550c5d139e14281231031134e07480ed0075133623284cb90ca12a20fdc1fb10c1131e0a2863c898b353c2ce85cf02823554330813a897735dc18544a38c0203e2250c27f03d905a60fb80c2826b05a409a449f8576229c41a434187de0fc41a0449b87f20ffc1a043b98bea096a107c31b07720c7a096c0e5025a083c5a443b987720d0224bc4d50925123622a840c88c3195c12d44598be6123c105c25d04160c32222c5dd0929110e30b86210e8e0abe29c86fa84130824586832d16f108a6077864b0b62046c31883e90bc90826104838f055e2cba104c209165e0abc11483e588a62df2114c41104520e5c15d88a707c20b9a157c24b01de10342f9825b16ba09fc5024209967208241578b71071e0f945b4438f88aa2da2157c0f104962cac5948455053f103432585f31012097414f858084132ce41048b2e844716bc072420f830a2d1a104cb5d16e203c4107845316f208245be8b47030a0abc15d88a7044614c417342af86f20e3c3a981c7055e04fc09e853302ce05621b3c24b081a17cc1d0837906cd11061dc83bf057110fe0108004886f09e416a861e88031ca412d43ed84b6370c07c420984122dea1f5c11b0c62043c1f4c1410fe108261a5820887cf0e5c418859705750f96077824b0ac6203c1d043db8e8e173422443d59a9e0f3608d87fd0b990f2e0d8864a853b0a74150855a87830e0422b83a0876715943cb83b1889635421d1c7471b021b6a1bfc3790be60d9e41682b88447104411182b886c70674198c52909c10cbe13f811b10310bde13f82df8bde096a166c50109290abe2088511027907560a085b4829f053c0ea42778746002213ac1cf070a1d4a114c3971062088e166866a84230adc15d82bd06f220fa107c3a10ac6082e1bc82bd0571082618586190c2e35746b7825d105e09e2071c01f0af101b6071806c840f03cc3f9420188a612ea0f6c24b0aa107ae0798daa83d3007c2e841c581de364206fc0df0c6506ee079833a837303bc2af40fd85f203f20dac4810ca906c612688c68263106441940b586d202d2032c42500c904be098823d025d06b610088ca83270f0c3a0418b884209aa0b2c37906860c7a0aec28504b5056e10183c1048d04b6072818503062c3a07ec3f907fe0bec1358269083a0cfa06ec2e102ae1f8a06ac32b0741033e3ec85b6819b0bec15b40bd87b6098a05ac1b909d1) (q (ReplayFast.packedGroup 6 0x101c14a83f70462209c131815908be0adc09d83ed113e05fc136888306421f02027c0eb01ce0d74040834306ae013c20e8091049a100c1fb84070ef21fec1738295099e09b422f8321113e0c2c2f5862108f60a0c49f81bb120d11ee17088a086bb0d5c027841d0122100c1fb8407048608c43bc87fb02b20b9c14a84d108f6117c44f835d0f61117e203824308f608fc099823102b2014447688a1120e170c09087cb08be1f323d8c8a10506241a1aec23f048604cc2018407052a1324136832106ba09c43d78283000e055c4b447af847e090c09988c31162055c3d887bd0ff10d7617085ea809f100c1fb80e701d60d74026c04f00990d7620183f7047e101c12182310ef20a341f6813308f60b9c0ac805111da228448381210f961ebc23187c483db0fdc20382430462265c1738159056e07b409d42cf81da03a411c840707fa090c11882cf007a05441ae4779884a105c3f7435788060fdc11f80e7046203ac1ab8581835602020f5c82902f9024604889a308060fdc07380e901d6248c3bc8081009a0d0c4ae88f70b0207ac0524581917609442018407127206ec00e82c50c420a544d3830b0b020c844c68805883a09b23bcc9a304a206744ae80e701d223dc3e18001003a1de23e1c44d0f8502464918091100a201a0f5c379000207aa403c9a3135e15fe07380e90656028c05281c70afd024649c89a3012220160c389ae900300143104091847208fc0ca83fd08060cfc047832b135d023e07380e90e961e0c048808f0ea51ff622685d28ff710743f7cd9d04ef0fdc13b44a3800a128a3f3c35513651f7645f87dd133d1ed64bc8925030e27021f6c7b507da26323eec9bb08060fdc203828305ca0a5402847b587da264c14188b88efb0b843be899e8eff039c0758d5d1aaa09e46a8834311791de605289388e4318f400286008e0709ac13d853e8dff1f9c37f80490ef1001e07680eb0e421c0c00387b08efb0b6416e88f68ecb0b6c31e475186220022398c24d049e267a38cc44d0b5d05fe11c824302fd1c2e125832d0e11050e43281428e03219441146f990ca1fea274c86509d10a7e432829e89832194260467790ca19da1e5c86507950f0643283c089f3219427c467990ca1d92246c865091919c6432871882f321940bc45d790ca175a19dc865067518ae432862a887f219421f40d590ca035214ec865053907a643281e88c9721943da43a190ca0e82324c8650e1500de432803684032194100461590ca19c2205c8650815154e43285528a9f21942a7455790ca155a2e2c8651079169e432864a8b4321943a8458990ca35622b0c86513211286432877e83db158427f8253080e0ff43f782bd03da219400081410b121284432824b10091286250894a8b1300041258141115e22d44328179030622920f6c8b110ca00040f6827f1355113e13f844e8ac3094c2afc40707fa0b3a29dc8650b4d13fe41382ba88f323b445088e7120e1604481405181da039c028444f90ca07b2226c8650abd1036432856087db1f74461827f134d01463be83ed0e02014437c43ed81da039c2d0406390ca115c03143ad90ca17d42f885f30a721354206817d09fe12520b7c16f02650e2e1df833e85df106422642c384fa0fb2150c1950322120420f84a483fb113c26f838a83cf171433c415f890212b20a1c8230e6103be23c8588818f07f4063402b849a0474077827d0c9220ec31e84010bee35741d6874701ca079c29f802b02860a844c8414385de057c16186150a76050a3fdc2510abd12fe3348d551aba0d2c0d284bf0ce909d619582748f77046c3dd80e48feb20e418647e38fc63024600838117fd1f8e6b38387070a31d2220c4410fc519fe3fa867f173d1fd61968329195100562b8811b102200523efc481063610743ef47f389020c723f6c03d05fa05c23f5c41305720c7418f83bf0fc70dac24f47df8fbe09b23f0c8a71b460aea3efc26f10aa0c723e9c2cb04d51e161a184e081e303c43c247d182ce087a3c2c0170f091f0e2dd881a8f8306043a9476b87c60b9a1e2c8a7078a0b4a050c27f023602822c0c0f10b0113e612784f8891b093c246462b849a157a21fc24f087d07ae12881ea8a7f093431540df8a7e037a393c2990ed5087e055821f02b1041e0858727020d1efe16a82b48273071c09c4259905e09623d5c329064e2f6a274c24b09d11e263c486968e230d2c38885028f5317fc30b47a78c4217d43ad47a5810602022b9c4550ae51c4616a85ea8c1f17f43008d810aca183a149c34b05251a5e6ae8d550c7a1c44087409b81360c3a234c34b034a11a42b1420b8c4217d4193820a853f092c14f44bb90ca1a5a149c4bb061618643108d550a720a4c34245d98bb20742149c18102ee0a4a25dc34b097615523d1c45306cf21941b347a1889a05d60ba83fa8f3f0d2c185479b8bea1884105450d90ca143234bc24b0d2d0ee60d883b88f2f114c690457386960b642b940c585b203123cac4531a451e4e2298c6887d335543a383e88a0b14ac2824791803e005c562478f87061fea2f1c1a50bc51ca6394813c8e2304543884677849619da393c181022a1c9a1d8c3b10aa91e362298d368f17114c3e944c188a613023c4c47508dd1e1e0d2881a8f0b358440d478188a632c2079c0f30cdd1dee2298c7c8eef008400e8b6481e7) (ReplayFast.packedGroup 6 0x35741e5829b0c790c5615e840a8627093c39b42f1823600f2172cbdb03063352156c2e5055a152428c42e599fe341c1958bbe859f0b3c0c1818919c10b3e5f48185175d0ab65df854917c10a8665d82bf19a50a361468a33147e061c504428d851a295c0c48a0c851b06140c18a1884ef0e04324427384fa095a132c88504f10006000844084c700043f042618002127a12fc0010fbd092600087ea848700041f3423f80020ce211cc00110a908c6000884a84470004439420f800221ba0dfc001037d07b60008370801b000400641ab80020ed20ccc00108110646000824882e300040cc4133803e0012095c24b0e9a0972079c2db1b5d03b6243831681d718e413440e984fe14fa073c5b10b4d028e057869881230de4325408f84f6010a03fc019089901be19d86010ab5014608d80e4809b0b54139403d849a00f408740018002260a024c2dd008f11543c7403d889a16ea004cd5d0ac1001e40f859b0aad0006000895d0012001c01e88f712ba0fdc07680e7080e090c118815905ce055c37f403d8002011c47b895d00120c1411f823100fe06ac42d8485136e0c7c44b81cf1005001e3988001133e257400488f7003e11342dd80068013000402380e701d606740d287e70101001e00088f710362572000c23f000e011c01e83ed0012000412680e7046203ac0248343010206740d5852f0642113400285bb0bea096c4ad89930cba22e2024c007007a0fb400480010255011622685e8807b002400380e701d600f404083430002012201ec047000e100c11f823100fe06ac24282c5041d0026003804701da03a411c8231001201340ee864d0686209c15d855f007a0114024c12b094211ec170827f11e9001e0238007080608fc0738407046203ac14a804900a20c441898081098606aa028c0090472011c0248337000e097c047827b04620ae402681dd0c9a0d0c07c85fd0266360449280f31381013607380e90149012602380e701d208e4118804900de0de4023804d0a5e100c2038007052a023c20c823f01ce08e411880eb035609bc04082bd06860c5402881dd072e1054284843b08720a8425280910212028a028c39900a104ae12684a2811f011c003827b049a03b407380e911ce023c19b825f121603cc2e9844d000200f4052804481e7061c02380e701d6179c0be819d038e1d44040408f849a011c11f80e7046203ac297804d000a180407c83430b01013607380e9047208c400080498012029418e848703b9001e126804701ce08e411880eb009a023c003808101e600240e381dd0092121c18e8337025604cc49d894d138200740f64133868607a2095c8e911d623f4485802103d903ce1a1837900020ab4021826d04d2107415e80a301222422051c243047e04ac11c819101d203ac4b08925129a22fc3da811b0e3d024616d85691ae20aaa003c08f009a011c1fb823f01d2101c1fe8243046206ac1aa852f090a0c7c1d283fb012205c41328049082a164409584c91212001c4b64091880e090c1fe823102b20b440c588d10275023e026804701ce03ac0518355090a020418f81b5033a03cc210808f0122174a079c239047e0654000819d090a093412184c3026604243fe808e81470134023823f01ce08c407581ab010213fc07480ed0a7a01141a183f704620c441cb8d6504d20984159845f0f620b842504091849a0004226408f9a9e1f240e38009072e023c0c18931039e2452047c23f0472090c1188953039e24ca026c047009a0cdc40240518efa1282026c04701ce03a4052839900020de40268419048608c40ac89090fba1df4027c4550c910136121804701ce03a40528399009208fc09583f7080e0b943ba8403046203ac1368313062202040d5826302b204ec33e84c305e2117c3d8877d000e1ebc1418968800f090c118815907ee101c172877d0f5e055c003404981da03a420383fd031626fc16840478122011c4b2804d139e0934201823f01da039c074823907fa090c11880eb067e065449381870092013c49e89bf0d0e006422680af0362174c3a586010bce0cb40ce898f0102010c1a185ca809f013402389cf124e061c048824d01ce03a405180a5038e00040794049809a011c4e78927030e08e411f819507fa100c19f8965129e230411f80e9048603ac08d812b0e3d011e0268091049a100c11f80e701d208e41fe82430462013c028833f032a011c0e3800901460004024808f1232229448b818502ff046c111408f848608fc095832b030e023c3dc89351156046c49940498806101c210841b04ee0a341f6832b030e205a023c051009e01340488403047e03b4073823907fa0cfc0ca82cf0656061c0bf808f0e0a05f43c1893511d2173c02480470efd0b3e11f8239048608c448c88a504ee245c0c283cd089109de45282310472090c11f89190806101c210841b051a0fb4490813312520c9c09087c680a3013c1ab804d00a205fc49541ed8ffa11220bfc1870afd0146201840707fa090c118817f084a209c0ac829503da0aec000833f04da0fb4028847911e907b60bf824307fa08fc21281330806101c14a8239067e06541368109059d05fe48d8276809f277c026c40307ee039c075804d009e039c07480a303b6039c074804f014a0de405181c701220fdc1fe839f02fe10740f6417f847e090c16281330806))))) (q (q (q (ReplayFast.packedGroup 6 0xdac056412f885a062c1338419025d08c609a842d05f60be4134813505f213740188311057104d627584dd085a00c41dd836d06d60aec21787e508320e64021823d026a08c409d8859045e0542217c4dd085a0eec1b5850505750eee21684dd085e0b1c1dd442f856e1372216c24b049a33c2215c42b0dda1b9421786c2885710b435f842b0d8110b6218842d0dc5142628a82190a1d1416137823904d913ae128824d1a2a093412782431a210cfe01783350a920cfc13544dd849e0934688448b8dba1b8424586de806309341288d14805f0b24275402d806200b401786c880631ab401886a4819b033413340c78dd601cc03886d3018e1ae214bc3990491048e2af8509052e048c64d4433872213721ddc3bb05750a5e08d850883bf048421940bb83be0a5c05d44e78a8a15042a18892871709b41c5826a8873008400f8a82865f0074392431b88ae169a148c4110bfe17cc21c80f881430284564413988a62bea080c45315bd03fe127850c81a3007c16d84de814327dc55e80a10bd603fc38a40a193ee2af409c81c70202061408d80e50b5602846aa8ad908322bd406887d6827304e42e6874702020a4438a8ad9030a10640728af5024627da181c01f15210a460508abc82730404302817c820314142738af6814327dc2738af701422bc4193813915c5028657189f7020217ac208813906420c6c297834315f202840d28ac8827304042f584e715ee0cbc0c28ac8820327dc07fc4e715ee0a1407f85bb0bfe17cc3b68af106062b8a07fcac909ce094c214842301fe040430b880b15ee04e457140ff89ce2bdc564861710160a1409082530852108c57182910f6e03fc09cc1390bfe17cc18185968273054c2e9813902f9185e2738af7159218160c38a9a89cf27dc273868d1592060c54d44e78d1a12242738a9a8a0b1bf457b44e78aa214142d58d5d0822139c190832915e20c6c1a1860515c505d61a5832b02e9181e1a585628bd72bd420d8ab28b2f27dc578827f0ed915462ec85970e7a1cec2a8871b003e0b6c2adc27f0ab50aae18382aa8af3060c2f681788aa3154438e404d857a0c8415b804d063515462ec85790aa2165c125854f0aa61d1c6aa83ea8b0316bc2dd83ea8aa3154437a801d0e7915462c0859707ce1bcc3d385508bd31c6431845d994fa105c53c45818af216c42c0814101f61cfc36d45818af204f40e386db0b0215422e5c5ff0be6185c12b4203840623321edc3db044d171e20f8dc4876306941d845c1804202ca27cc7cf0b821902099c13309f102c60d280b08b87060c34586328b0b005c2e2458183062072073c0e70c6514c6298872288df194c237457f88aa093c3b085a68167093c059438387061c8a04ac527091e0cac391807b012a1be2058c0b10c2115a60d2862e8a3f1fd403d450d803e1132187c381061d140609087ac888f1e84223423d847a08d40a88215027913761c68190843b1c1c0d28115097a138c19e40bd89da0f4426e821d0179089e0c28504810b1404042851e844b038411382250c7509ce13e82730dce03e2282c12301c9137e126872089b3122426f4009849a0022264c14b0991131e22b861a894709342d043f388a614121e8c47d098d0ede24383d0841b08341db43cb85321dca14ec24f05390ce612683ca85df13741ef84d882eb0944251406584d6109419c806509da0fcc0ba82ee8a0f0dbc0c8416b82d621b2187c50d061d137e283832b065a32da05ac1a50169051626f862681ef051407b42338bb208ca23bc2510df21e7210cc3df0431058e0b1847687770eec1eb81908abf142452e811d148500261708453001209e2222c44502f9088e3218374841f07b416382c90446083c15d455b84961c822a4c397056914f6242831e8a33092c13e86710f521752289c13d0a260f0c2de4509946a31ac0908c56820b1a240824507975a2ecc1938ba689ff2e5c5f1818517590c4e00d831289d70b1c0c844d184fa2112255c25109950fe619b87f286eb09342ea40ad866a0642006c41f09020cdc2c28043094a0dd4006400380f602b400180a886cb103c20984aa867309b40328301047d0c0e208827784fa10e430341e7822a220a0dbc45705b609da0d9c43106ca06cc0f381b6818709f419c406b829a04ec406814f007605ac181806b07f2030a06ec1a501b90c5616d801f062a09ba158c01f08aa0ac202ac01700ba01542a940078032093400344cd88a61752264c147108605c2263c4250e9d128e400830a813b0204064809c88cb061c2328684811f0c84047449f87320b2c16382c90666064405280ab87c61fda052c0ab014a07dc435447b88d6022223cc283098e171a22fc80d0e6618da220c4f50d2510ee2718411081e0d5426e443986861b5c12d407d80fa02aa205c2d90f66123212cc5ff0be6096431e4409873a21c21f3c41107320f9c18f4407899a124a1f3c4110732000418e40d9872a036405243d1872e0c721dbc3d107cd02ee1db81f1017508560ee82150275100e0c1818718090ff60d2866087f70ae417143f780361c220ecc1f503b205c21f6c28b1ac906ce0d984ea87cf12e428d43cd86660642044c655073a076c04443b5856e0e960cc82b8873f0b2c0f64371849a002433a425f866e097a1aec0190d750d5e28385a0867f0bec0c84339801218f214dc24f0ac2) (ReplayFast.packedGroup 6 0x307c22a81ab801a0d82058c6530f1102b660980b1015a301c61c8a2d18463154006811b08ae09a205ac369016904460e08a2c815b02c40d582510222003461c81f9045202b422b85a102f6088a056c00d184a30dc62481a5069612fc08e80ad0c320a8c2b042299872046c114845704c208c41254261983a0ff45c64229987230940d28727047107e61148261069607e2130c00d08ae0c3a0fcca23001a0e0422b811b049616840bd81f8849730641fe8b88845309845174223853e288a0fcc34b044618a4184411184a202c40d5822903f230e4132800d0ac2169c6aa85b10a72092c0d28111023a2e342f38c4684973074610854b170907e60d580b104a208a461c824b188630f460d8457023a07e2125c2b3035508a612582291871092e0068c390496098a130c11b04c108a600682d108ae08a45108a2b140e06943a14229801a115c08d82e3063608e42d881a504510b8e08d8b9107fa3082168cc25145e2e540d2840307a909460588251181230e40628bfc8583301406a8b8084a300340588c091872115c0d58bf9034a094460082b3883a3712125c4810c3902c662680b1180606ac2c7824a84531f3c5c240b1816231320bfc00d02fd02c60d58c03056602c420c8d9c8163312c0588a288427003411440b18236084c0588b8485670acc61f42b5830a15a2159c4190fb50a7e1a5876e853b0ca412441ab83563132149c27d053619c2134c5a70b6218cc5c941ab8356304a130c2611849099622b8c49184a0474130c3fd172909461288c04835706ac13042639886115c60d81a50a8e2e2a130cc390e4e300c103c00d0ac235541308a21034a0034103426182361c1c60f4207840e060c50342518e862e02127c00d0899071600681c4849b0f4c2db424b988a312c08e80b1183d06ae0d58c4c84930a7c14e840d054e20fa0d5c1ab1825091e1a584e8835706ac61c8c31048b0d2c11ec455001a14842b041ab985208f4601824508461f6c0d54245980612246ce8c31187e154413e82910ba106ae6168c3d1882306c08e827d030a06aa11ecc030c7e307c62581a5098907e60d281f88473046c0fc423185060dc2117c5dd0c65085e3dd81eb8b5a054c6c081ea811f108430784210526023c33a4213865606243e784f90c4a16b425b849683ff00340d28045089a06042dd85770e19064e271819283f3003436a41f7828e05c20eec48508360b020e1c00d0e9a14b20e0c00d0236039a0dec00d040d06ae21a846701c9065e24284c2832735746aa80f9114604420b9c00d080d05b600687c282bb05743ea880a82d3107c175415188160a0c50f41358572229c269412f890e0b4c16883370666098c33540cb87ae141a063c00d0bc902b6132811081470e041c38c1a80d3121418e80010a790106141889b101500c639b800d849e09340068d10805b135c25484e0801b00c400682b9071a0adc125824d005a33c420e8337036a06ac133402d801a0ae41c687e9056e0934056813b027a05a4020806918622b8c5e6802d014502b6056800d0fd209340a0842d03da31cc68e8d2118622f340c4843d0b5a360466480c1839e05f2056c00d106102661c683fb0569022e21082ea80e70efc1e6407188260d9404c84a4801b1374006842c8087064c12381ff0bc1003616482c7059601cc056824d00621fdc331808b01820aec431839108660ccc09781c7027a00340af80710f321ae406386ef0dd60ddc0658043026a1b4a038c24d00e21adc27d8d2080e309340af816d02a213ec0fd81950dd20704038869e82bf2f4c5c481cf17510546126816d09f61ba403a86d0825f0ccc33187f7049a04bc36586a50d8e1b3410a81fb0d8a032c20e815e825f0ccc15d83910cc61fdc006812f03ea07741178217042605440218377010104be09786aa801b10740068481095a04d611e88c4825f1b74370824d01961b3c0fd8197032a0dcc0e0848b0d3a01c45e740cb80ea12445e7409983fe091a045c14100e600c433187f7059609340df813d042a07dc0fd8ae3049a33245e68c3118e602bc0c186a680e710b4165817307c60f841f883c707de0acc0568251049a0294060823115c22d645e48c2d015e1a8c35c86b10d66032c04c86ab025e13dc13481f907ea08e425881350972070c24c86a90d4e1abc0de807301161a6a11cc251049a0b8a097c0af0d461acc04c86ab0d7209441268d170a5604bc1244231815a0acc0b983ef085a0b2c1f180a501820f841f8824d0462216c29e824504c230c4126823915c509861268bcc847308e405782490d72098435842e386a2110428d4269815e1ac435c850f0492120c23f8261826a12e433286a8849302bc12782510d461ae435986b701960e2211cc24d16b908c619b8481062d062e18f831909020d020b9c42d056602b4128824d005e3454199831882db2ba40578c36818f031c35041358d621ae425986b4815b10b416382c9015a06ac11c82ba82630b2c052412f83f2091a056c4dd006204c415d843306de0b2409a80ad025d04d609a843304c104d6056836f067a1c4c33e813a826300c409882c905c504c626e83dd03220dbc05682b3049204c4097c135049a04ec0b6812e826b09340b9812f88563462056c4dd085a00c409a83dd015a0d4c01740ad885a00c409a83dd046202b426e812f06da06ac21983fa815b)) (q (ReplayFast.packedGroup 6 0x26c0508a9b030608bc57a40a18832164457c409b81360e1a04ec09d0142060c2218ad7045f047411740a1952e17bc54c409d878e026c0508add153e0ca43cd85b10a72027204dc6070696069430f85390f92123c04d43c78df2012c1c385af0ba60274162836d1539025e56480778032025c121825300ee089c66d804b070e1bdc69f85911a71025e00c8077044e025c1218d38812f006403b83e1070e090c00c8d3f078e0b1404b43e18486336a03bc2af07c2006414f84af0546166c00286f9044e0f8c66f86950ac606741a1807717cd0f8e00c80050c0e1be41f184190b22174c2d786fb17dd0f8e20c83e287c3006437c85d30b5e089c1f083e90df6337a1f4c3e10032089c5f343e180321be42e985af07c21bec00c80050c0e089c65d820b0db60f8e2c88ce887c3006400286071762012c5f782c517d90f7e0d2804487b72b341628aca87af0ca438843d58c3e0c1e2ff848f0775027637d8a9e80ef060c0578d8d00ee0c1c041809c81030324040404b849e174c0c2804b08910f4e2e8801d048a2972050c0a10b210f1e1218cfe87771e7c3058674876b0f7c33543b384fe09642c043ad8bde0cec105860714fe17642c84391803200745474097849e174c129809706da2f820b5c16b027508ce00e823286b312ec3cd42af87660e4415783bb06b20f4c1d68231167e28040c283db08961eea1d6cb5b198e298c00e818502fd0d661da84890b1e0d641d683e0876b246c6ce83d307ae0f5416583b50fa50eee1d983bb078d0f865ad8cc703761e9c39543d396be08c468d43b387220abc1d983d3033233c41ebc4590e5a0f321eaccf316960e8c65943d38c7e34720ccc2cb0fca0ae420c819904d50f36002820a87670e4431f82af0766120c2618cf11992116468e43b3855e0eec1d941f983f20c321e3c2271a310eee00c801d15150ece37c8cc90c3e347a1d2c40f0c8a0b2c1d287e487230e4468c83ad84622d721d1c01d070d0e462128b5d003a0914526838714cd0e2600c838682db00740b64387849e187a1acccef04622d2a191c1a501e1025e5638cdd09b2025c5d642af84863452122c11b04670e243d64231803a089e12785d0840f1bec5c641e1882605ec2b341d584d2081c11840519872300c0288322839b0a0c20541cb83c208ca028c051187215fc601411188aa0732028cc3900a2300c5c6845505220abc60e405180a230e421281110396305460782451821072e61c80510826109408881cb084a30e40ea8c2308aa099413487471b021bec5c941d5884a089c61c845504c209442ff8d550c5a0d2c60d81a51aa2054c09d81d51715089e61c82271869072e5fb8c0718022ff40e5834b0c5a17f46c0817b0cda2fe40d2858b0aa90a6e0d282fa8227055c089411180a230e414d8111064711545c18c0b05af09940c183a304d1081e6c085ec822330e4028829b084a081c22a8b930222308a00ac27f0a3a00542fb42079872014414d8455040d089e22a8b89044e306214dc42517ee2e0422a8c0705362fe40d2840303790a6e5fe829b04be2fea14dc45504c20b642ff851d143d099e15f801b010d089e0d2839081cf039c28e41cd85b205420e5cc0718122ff40628c008097012c0bc40e38bfe156407141c5803e0b6c32441c18702192a0cdc2db001219241a183790a79054625084510c9102b600f80308147163412840519826014461c80a302a211541328747015a307a051c0a3188902b662582271451014602880ad08fa066a0cbc23f094905460a88bfc81cf357412840a3832e014420c80ad18720eb40e082c50146039c22b8381078209a41908d8102f61dbc1ac8c4b030a071406a83230c22072c0e6819f17120d2416b82bd04ce09ec14d42d788ae12ac3a3838100c60b5c072811b022e22b4454823a81cf106461b872701cd028e1828c250146115c1d940e7984a2e540c180e705b209441c381bc8767308406a8b848583093c33741c1832e30e40568051075a0c1460487e308ae0b14160419780a202b461c83ad0766065c6218c1b08ae2e2c0e08a248767065c60043ad8832246a1c8c18303790a4e20c8590836f007c0db41f982f60a7a028cc2900a207e461c8727188a0a4c618405183f202b40288c02810f06c4043405198721c9c60f82650e8e0b14625818500a228a207bcd6f04c900ae08e827d05b218f401580f68713093c2dd4387821a02c20fcc1f918510dde0c2875903890dc60588250863709441f4826483f307e461c829d171d0036006831a81870034061436f801a17a21b6c00d0af10dae006858481cf00340734365801a1822099c00d02650d8600684cc80ab003402a4357801a0fda1a9c00d06ad0116006804486a300341d6407f801a01fa0a1c00d02850d060068700862f00341d940f1801a03c2188c00d09810c3e00687388613003430142fb801a1d0a0bcc00d02f1025e0068096837700340dd4037801a00da17cc00d0eb90806006820085c7003430a41b9801a06e2168c00d0aa50ace006854e854700342ab429f801a1712148c00d0b4d09a600685a084cb00342654263801a1622130c00d0ba909460068560800b0034002424b801a14ea118c00d0b5108a6006855c844700346cc41f9987e30a461c81f918061f6c622811d186209f416c829100561a020fccc3f0852300c3ed8c390aa2) (q (ReplayFast.packedGroup 6 0x35c00f82db01a203fc0f4835b0b760d24168857b0c6e117c0a9805881af002c01f805101a618dc406845f02a605042d98a6881a7002c01f8051009e03ec02480d30832035c08b801f03d20d0c348859101be29da08bc419001600fc028859100fa34aa06bc1a501ae03fc0bc40d7834a16d40d285b91b02353c0c1816c81a710642148253022e07f400f82db01a203fc0f482d10b760d141a4857b0b4601661788d5100b2015c0d180d305ea035a0fec4190b2207f2101c15705c20dc20feca6d101a050431b81530b65045e183811682f316ec2da41178b76045a024c1790092007c005803f00a2117c06f8a6282f303ec024804f001600fc02880ff0b76045c00f841901be16445334049801600fc0288179001600fc028804f01f610640058049022e16e46c0868503062f1a0bcc45f1a1d045e0d285b481f7045c07d8b53001600fc0288179039701f45b84179853a2c3208bc0fb009e002c01f805109ee23ec47f8b4d00fa2d9408b8b0681f7002c02780fb19ea03fc309411988be01f469240fb81f6002c01f8051101a050403e801f009e05e40c18be1003e05e40d38183179903ee005803f00a2013c101807d1a4e060c406814101f616bc247859306f2054208bc183065207f42d785d30c6603ec08c81170395080e0058bd883fb17cc247825d04b60c2c0fe830c8397353c0be81a3039507f61e483a706b60bb40fe41a785b6007c124800501a207a43068255055505b603e8bd481bf20340a0836e809f037c005803f00a221fc0a88b4706f2007c027415183b618dc3e8880c814b076c31b880d02ce02941bc821e80fb0e6c34881db00f9037e0058cd2814b0b64027404b8042011e002860d05b2011a024c5911a2500fe2e0803f00162da201fc01d0092002c01f804b003a029201fc049001600fc0d3801d0376037c306848702a205b20d3c01d048a298201fc00b198600fc52a416d848a299a0b1c5650a720ec20a8c355063e038e1bc82b081bf0b446aa878680970b6c22a8150809301240258b7080ef038c130404b80ee002c024804b0eee0b446aa84f701be055c0b140df83d203441ad82d10af606c432d860d05b6055c22a80870562016423982ed06fa037a0b1c2f11aa20694528404b84061ddc668829f05a236046aa83b11a56120c0258d29082e05b2024c0770092002c5b4802108aa0ce20a4c19d034e06a4394814902e1012603b833b0c1a058c024800b04070074122830f14d1058e005807706761834024801d053e12bc19d86210bae174c10181630906130c669804b19ee1eac5ed82e50a3d058e00e820702c6012c69a420388fe105c101816d884a175c32c801d05a20b840ab816d09421a5c0ce834308ea14a4270420799ae33540ba8baa8407007419d860105c209143878a6c82c7175c2dd878682c30b840ab80b080ef34545ae800b003a01da092c48d16d102961228a6a80ef001430680491a2100fe0ab845506c900e6010801d0e69002e121800a805b01741418121110e0aca005c02d00163202016c243001601dc01c802d187d00e604480770016090c61f400b814a002c016c657081200e4406400b8016300c00580a5024a05843f282cb05720e4c0cc83a50b1e00b416a82e705fa00fc0a08479188900b616a82b906f220dc5168483051e00b20b0c2cb05720e942c78379033230bc619811d0a622e22092c00b183e30a42218b8e81af0a1c27985a4814b02240058c03011202940058aaa814b022409280d7001602940b080171639058612782270b5e174c103824f08d210642c8859d172502960b08017014a2c520b0c469049e089c02585af0ba6081c62686f50b21049604480d7001605845898017000a089c60e84190b2204920b0c0d70016305c58985ef002e3074002820b18420b14092c6071845035e044800b154e2c5c5118017048902962218b008113195c1ce80a501ae18dc40682030111048e14181de812f09fc2b64095834a0c5a005c1230412025403b800b03320e9416587e50b1e0ae416a8379106e23241a180971666120c0164097803a06ec04b400b841201dc597807702fe0a8c2be82e10466055c26f8057001628f2091c209012a01dc597807709ee06ec2b1801d0c5616ec0b6819f054615f40d8865b0f5a0b840ab84df00ae0bd40058161024a10a413e8122824b04942df82410d1e197c106816308e1082603b8c7282ff006400e8a8481fb0dd4075c48f0bfe0d2c21b40a184fe096204ec1b10c0d025663380778486025403b82af014202745b785ef01362d3a04ec0a1013a025400e823117be060c0bf8a708143027404a8077085206640508b4f003a0e8c0258d030dee1642050c09d012a01dc15780a11612178c5b98591058a0822050c3b3003a0e8c0258a75058a29da04ec095055e090c5a1801d0c561604528402d85720e4c17383ff05fa00b401f88430a16052436c409580ee0c1404a809b859603f43f24095855e027404d80a1012a2d4c2eb83d2812b03ac5818b5703060b142ce809516a908be288872281d710a400e85d70096174c075859106da1652075c59d178502862f783b3088627ec50a83b307590276157809d01422cf41188cb8814317bc1d98a52813b027459e85d70b02292a04ec3b3075a27fa04bc4df0c4209ec075407780ee025c1218af0812f01dc1578097013a) (ReplayFast.packedGroup 6 0x88a0d3c45519a5066e2298cea832f1804143402f87da00ba0c5c01b1511014616d805082ff29bc13f8cfa82df149c247822e82cf123c3ad4001890200043f94027850a148c2f98013004e21a2054c39d0cae0f14054416588aa349a0b0c4551a61057e22a8d1082ab115467a415188aa29aa0a4c15f05c5045e1348d81039e1f241b1835281d7006431540e788de094206bc28b088d027e13e827f14d101d600e81cf070a06ec37c829f0c42174c25a8889013e01d406040ad801231ca048c59302f60daa006c501068216ea004c009001a035c0068091001100360068455015a2cba006cc670a9a00341268c790012011c12882911aba14744fe81bb143d034e13f825906c102ce29581a50e0e06f46a884bd02aa06ca025c2ff11310036004800d009600240068091848631e2025c07d0486034a006c04b001a0244637800908aa066c59340ab88aa0b6415340918012121422a82d905560de4324801f13fa130c0e6400d809602cc00f8b2516662cd40068b2280a3007c0f481650c91012e63c800900a201640258c6f164e2fec229832e8097002402c804b049a03aa02cc39900d101460288c6518fa31ec1858b2880a31534004804700a22fec1978b2680a30024023854d01ce012e16587e505721fb40cb83bc808f0e643fb87e9114e0b9c05583dd022e062a004cc8100120164023804b034e31e2025c14909062ca422a80910e5e030c0288b2d0c6e20340a8842502ce012a0a4cb29048e2cca073c17f006100260238009164a31a43c980e7036e3192073c1df146500260048091008e2cbc1038261034e17fc28e8a368013011c00481970a9a05bc06182030292039c51d414982de0b14115842504c209442ff86530a3a09e4518834302920582101c16f0186080c62e8b2d1562055c00b8293147508ae598822184c20c9c1bf8678840710940b7826104a200c42ff865305fa09e418b8343033a2cbc0b0c157045605820bfc17f06ba2a820b7c2d505c20adc15d82bd06f219c433c8b2d058a2cc2004c16f191e32341a5800883530ae415d88a710f20b9a0b7cb2308d22cca052c45518f1027600b809c808f011c633406389ca144a02cc00b18bd011e0238c6c809705641bc822103521e14464404782de012c02c8c810906130c0318a3d039a007c023801f0149018e51b830718b101660318c75165628e462d8157008231fc20c805880c702441038063147a080c62f8307036e07360e68b2c8407318c1188c8880c7106421282f5061a080c1c080630c460e82101c4250832080c594430d98b22c8c00f84c706420c5217ac41918fa318c59a801f05e90c1e594804118ed0bd60b082d082df05bc636422b88e610441984197845608dc0ac885882df09341ec80eb98be28f45978ab302ae037600b8292818b107423e84ef032d024616c863480970314075809100a2012c6418c5b18ea00841c3404b80960d2c2b98b2901ba3162048c0eb0122320c62d8c75034a0b6422a81511656206c1bc801f0ad616ea048c16f18f605440488b3282df05441bc81ef106e0b640b7404b809631ea075c00b18c203ac62d40c585ea0c1c0628c9118f60e043258b32818b081c01880c5003e31f4185c0cf18b103160628b2885eb0bd4183cc83190a316c0678b2a85fb2c8c00b8aae85eb3234075c0eb0c3e317a178c2b705760e54017419b803e066a172c27f01f309446ae80f90dce03da067c787019e044a158c2e10ab50abe15e87be8003000418f4047808e0142147c34b051d091613f824485570d5429e42a7890a0a963248165094103160628b34852701743ff82d0851f0b840ab85c882270b8408942878c420eea139c019053d096e005854c84ab09842ff85f304e509361708b2e848b0ca407b4241803200f2118cb351482010617081570081077e13f8230807b048414181b10a7e00f4328846303bd08c612c8260844f007c00d8a868447114c66c4143828619ec022421f8bbe05f210bc45319f50836229804e84131154651420788aa1dea06fc01701bd07f608e81e782ae114c063416f966e00fc594400d82c60032084c10902de042a07bc0f704b5078622b8d0a83030f7c383818103cd072e16e8157049a1e1a0d7c76304c1064e0ab803682f3115c6a6416d8ee600c206bc45505220a6403e80d6826315d4159411986660cfa042c3a9010902f621280bc81f711f407d406d8a8601b2016c017005901c62078070819b0b1c06640438786010a08bc3990261026616480988223006c21c403f81ea00fa07dc41b094d019620b806481c70afc1ab40b5835e02d206fc24f06c1035e21f805081a70144010811081a3046c0c182170c65028e00d80b280b3109422a82d906e1013e25d82908093007c00b8ad2807f002c01f80510092013c02c845f0426280a02cc45501a1013e02c804901f6013c005803f00a2072c005803f00a2106406980a30b222dea051c4190166035c1a581a50446094413480a3038e07840c940d7854e0a9441b40d383b618dc406859102a605045b681a5069635442cf85b916d607846ce405980b2002c01f805108be01245ba40d188be2d9a02cc00b009e03ec024803f00a201641498b6080b32c140d281831a9e173c6aa85b480930124005803f00a2034c02c8119003e06c430680e302a1016602480fb04a6013c005803f00a2)))) (q (q (ReplayFast.packedGroup 6 0x1643f482bd04ba17d41a881631a8d016e0078243001e016c0bc8ad704c20d045a8405b841e07b40df82bd0022050457a803918890086010805b00ce345202dc021001e336c02d8af119fe07b40df82c9057a05042de8039009630fa02dc1870e8a09a41288d811aaa05f40e3813f02a6202c5394021801e0084196805b1992061c2328243065a347c02c8c310f2e079202dc32d04a6003c13e840105aa1fdc15b82bb017e0e34169805b09360c0417f813708b62172010c073001e090c0078085011605e4130809500fe0d04010408b841e07b40df82bd028200e40088c4f08a609841a08b1c810b061c09c826904a236046aa817d038e04fc09e81530296051c087811515b2220c0ca822d02b101ce0078ac9008e32ec0f681bf057a0504036c039183d019e19684d104fa0b0c2fa85f10be6100429b853909aa0f3c66d818708ca0d441dc86950a6601ec0be81e10926024c0d1836903e207441a684f50bb5016e196825305a6126c17f875f159202bc60f404b873a11ea01cc0190262161a010cb1500b22d5a008c399093e0c62007c0111a5e00446888011001e00841968cd3030e1d2444081c702fa087c2e985270be614cc29684d101690086008802119e9004601c800f0022012c12980671a79012e0458d06807300440258039065a092468a404b801e004401c832d0492336c09b845700d6350201cc021001e32ec0c3815500d90086045800f807234bc01c8d11001e00e467a832d00b6334c0c38aed039a0084022c1b1058201140fc8667040a012a001c187065a097443d85f506f214dc29c800280b7004401c8cd102ca04da01cc00f00720044051805a80cf0ab41248d0680b72bcc14e8ada8073028c007801115e20cac1248ad8801f00e4697800f0072344201dc32b030e073414f82c1025e07e4257817b09aa14cc320849506be0f240338145069d003e0088039084200ec5768d2716d229ac00b814306d6003c0bd8640807703140d38338807302340518ae30072061c008803b00b6023c578801b07bd016e0c38af900360b0402281b1034618843338d3f07061c8c195804a8077108400881d30075012e042849480772bc419583c115f621f4066403988aa089c0184011802234bc01c814d002206cc045804b00fa053c0b5803a8097061c0368749042e06740d282eb11020cb408881c70876087a01cc0111a5e06cc008803900fa30e40258aed030e00640e683df06420cb42978cf88097004401c807d1872121c0d9818708422bb40e6832104da09bc025831c807300440b68aed0043005c5b4401181c600e40a6801100e6053c09d803b02a6016c625802105462de42be805705b63472039cd1d00e6098419c80ff00422c7a071c1b3030e00e422a806c811b028c57b40398072115403c40398022115401c8338802306cc03e8011011a01cc0a6874900da05dc3f880c6811b004403e81b3030e0f2c036c2691b021c5a008c01100fa0232008c01100fa01cc19c801b15ed00460d9801100fa01b409b8049067101b622b81b5065a038c57d401180fa0044036808d820a01e6018801f00362a2a008c4210eaa219c008819480db01f40368073067206f400d8a9280e7115c6a5406d80fa06cc1e580310036061c210808d0522098417d85370a7217fc2ac81a302fa0b6411e863d06b609ec135826d057a160c039832105520ba40b9807b00f20f240f183ab044a01b20d9ccc9046e01ac6738247036632ec0e18a5484af10441754247811608de11b82471596335466582671979093615f8086848f334c11b8ac900360a843858cba846f069c11b842119a6074c564423799860c4c5614231959201fc60f41198842046209bc18701ef0cb413282fb02e603dc0e1813704fa02d403c40bb817601ea0c8caf9039a313206bc41b045e06441b980d6845709941308d6f091e1d6c11540978462025c3b44231972a281c0698b8883eb0b54173863d07e207d2117c3ff05120e2a078c00f01e108ae1038bcf1796283c142876c840f098428c80a1142907d613d838a83cf2b640e189f683cb099409b8d8d15c507360e6827283c30cb424a41d38036074a08cc25f090e04641db41d995ca2bcc0478afc83a70b6404382bd0e0503a602184050949020e1aa8082804f048401340838902020c18f400586f200142fa827f01d20abc12b41cd895e3632081c23703ea040a0dac1e1042d05e62298d0a822305e43c640398072044461c41978456202a063c2910b32031a0c5c37905550606002820b19cd012614c80490315007600e8207151102a60ed80a8825f0b446aa8180824f2dec0478b7080c70764264839300c50436590808f1631041668884571a4103760a381270209033654889f700822bd2065caf9019e2bea064c11b03cd03163c88b40817b005c0cb409983322a42042c1e50109020e23e80bc81030fc40624055877e04ba029c4bb039900460e9884c801f0d0c0ce82b30ae20a8c2be805d001e09c40098011021a020c0408052801f067400b82b30ae2017406e8055021a03243d2800e80e3120420e833707f21054066809900e2032c0da40c1830e0302115c5650399088e22b8050840f006458a420387ca005c09c41cd8bea180413b41bd80ee104402841bb86f2000200ec01d002e2a9208cc335072e216c1da8118832f00140cb41b388aa) (q (ReplayFast.packedGroup 6 0xc0c19c402d80262b2400d82a1010d004e0108d110042334c0168d27011e34c40098d2d14d601045b4402d84be003a010c02115c6006c151857d14ca2d7402e82dd02ae015a010c00f083e074c010402594fe00b40934021801e107c22a80771521004e0078129083e11f4032842510fa13b414480fb01d2063c13785fb047e0d0c17783d1033a14d40fb8106801f003c0098bcd029a003c07a803b027a0bac20d8025004200d45f0402585d6106c0a68025027900ee00780f500760c14175842117b20ab412486bc8077095c0a6800f01ea2f8401d841b0d7a04ec5f38153032e285a01dc75510ce06540f9884c806b1af45f682df17cd004e0078013179900ce4188397090e1f6c45381350a2a0154076850f099e0862009c00f17da004c01a800f00660c9c10882d50a2e285a019c033001e2efa01ac0350026003c1218be0806b004c019800f177e285c0698bf0806706fc0a081ed057a003c011ca171536092c5864013801e2f640518a9b001f008c009800f05d60534440841b037e009401080331a3a341c15682f714f9008e009800f05d6053409d81531102071c20d81bf004600cc1958035030e05f406382c10ea611142e984fd0a4e022c05d40359992019c65d4033801e004c0a682eb1102106c09d80250042054c0df82ad19fe34e40ae8a72804b08d40fd810280430f9c1218214801b34145a9800d14bd004e00780210026009468e832b15c600cc66481870152032a019ccc9030e0cac6788d2108a60d440b38260804b004c68e800f037e07b416485bd02820af40098021065600946648187008a00cc0258c308067003c6648299011a00ea014c039183100965718013801e0084009841b004a339c23480290b223522014c021006600940078d0706521e6c3ab820303610096019800f0042004c20d832b006a017c0c38469039a00940148591189900a66148097026d0096010803500be003c01981870656009410580030a6e06c4014807a80bf00d4019800f0042004c20d805f00c2164403a801902ea060465f4075982e0f5c6114061865632ec0cd875680bf0cac054819b0eae09841a08b3c806b00841958033001e004c20d8ac9030e11a401a805f0b22064202fcaab027209d409b8ade806b003c01980a90272079a019c00f0042004c0f681bf057a050404c8075007200cc515824b163d00ce007830503da0af40df8141016a11a416485bd083608bc06e8647015e005c0d882b3028618042b185750346067c0fa8349068a00d401982f101c202e405b806100be0dcc273823a815f2dfc21280ae816b06fc0f68141057a2d241258a5680eb003c01083051596076443e842515fe02bc5568075152502be0f681bf035a0b240574099801e06fc0a081ed057a004c010832b017e00e404c80b51452092c58e40b5860a106c11780c5002e06c40fc8601016903160f681bf059206b40938425015d02fe00781ed037e06b41648305159211a457c887d084a2bec13a8aab015f036406b4013802634740098d4316f2010453e40678656140c16f82d50a2e294a009c0210656019c00780af030e004c05f80c5019733c4618879b0a6e1d02062c00f0042019c0578013017e02a46908cf108a608aa05fc1870656003c0f681bf057a05040228c31001e06fc0f682c90b7a012c690808d88a609841a08b5c808b161c0778d8c80772d8c00b803a802702bc0c380210656019c00781cd0026011461482df188901160c380a9008a34146a2845301ed011616f80248027008403380af017e0cac0c381cd188a011451481210506004c04640bf801e07b416481bf0b7a012c16384210042019c057832b030e07341828045002e0f9413080d50bfe02d61bc81f5057500961958187039a2d4c00b80448027148c2938013004a01ea057c021001e02bc66482df19bd02be65d80670133003c0f681bf05920af40a085bd007202640258c1e8133066c049c26106822d1a033caf70042003c0338ae305be2bd2033cad900422b24571800f03da0b240df85bd0656061c033804b030e2bd455589f7007a022c046c5bb0c9e0984405845d0245022e195816e80cf04e41d0829104d214e426a8afb059a05f2010c02100ce34f400781dd00e62bdc0238ce7011600641c38d4881171dc404a8c5080cf008469e800f0486003c0338d1d1a86352c229851880cf2bdc0078d07041e07b40df8011057a050401c8c4a80430084033808b1a2a0cb420d808d0b22336c0c38af11a7e187c1c385270be61bc2046ccdb0e8a04da045c00f03ba01cc0458cc91a3e34840d2845305f5022e00781dd00e6022c09b808d065a061c0e68093057a1fa40c883231639024e0c3832d04ba1c2c1a8801716f9023603981388117003c039832d033604ac13082bd0fd208c2033c02100ce33fc0078af1037e05040f682bd14e6092c5b840858e8a0252033c00f00ce332467881dd041e07b40df82bd0022050468f81a50bce174c2928ae30682161c58b4067801e07740398067010a022c684861f06822d4a045c10105362b72042c07303ba083c0f681bf057a00440a080850072313c62680cf16390216065809880e707742438397023220c4453813500aa14240764067801e32ec0ee820f03da004402dcb4719d233ac1188659022500860108d39001e016c121832d19be061c57a81cd188a) (ReplayFast.packedGroup 6 0x2252010c0050011007601f80ac803302b4006cc95001a328c22a8018801b003464a401b9676005c55f400d801a00660ea81831745004e00b81b8801b32540068781001f090c653400d860a00343c08ba30886026c64e400d81ea1e0455e808918262e8c03f859c800f02b4002c00f02d20014003800d0026003c00c8a9b179a2fbc2348be10b8e0a5c5c786770c3d00660028bb0801b00140038013001a07b40df82bd0282008a006c013001e2e9c54b8bb9178611a45dd85c7052e0e245c34007800a003c1628bcd17ce285c0208b0c800b001400d800d0026003c20f80a9006633c45718d1506520d6461840058026006c00680a90042001c00e8025004e11a41948c4d003207e40028a7e804f009400e801300360034054800f083e00cc0108d3f071230fa012c01d0026006c006800f083e00cc0148020803b001c009801b001a02a4007841f006621f400e802506520d642b78c44804b30fc69c824114e50076006801310fa001c007841f003600cc578856f15e9001e009801b001a02a4007841f0066008400384b108d2187c0178026800f006c684801300360034054800f083e00cc010887d19fe2b646828995133230a400c807f03621a542b181a3033e0d241a281a916a60de4037823303f2001c140811f064a072411d400d804a00b400e800d004200d430f8ae30cee30c201acc350f2a013c57340258042003c0098025005a00d430f848f0be602543ad8744806b00740068d1e804b0a5c2e3401d803a004c010802508d20212012c02d003a00940068d3f065229fc13f85f916f6005c078402f80fe309a016c021003600340bc80950036342200ec025001e004c010800d0b8e0a5c00e802d0c3e0d0433b8b1c805b004c00785c7052e31340168d4c803b004c00785c7052e0094010801b001a00bc00e8386805f004c00785c7052e30ac686802d839e06ec003402580260084006802500532bc42348af8804f2b542348adc804b008400d800d0272009400981df012a27e2012c013001e171c14b8adf154a2b740e781630d0606ec3c5400d8026006c013800d19e234543d18d20801b004c013802500b20034690820d1861009e0128013001e0b1400d8027005200340d483791a7202445ba4029804e004c006827d0a3215b43a2400d804a003c162801b0019009e0128013001e0b140108059005231140138d448053004c02c8025001e11f400d80210052014c51480d3189d00a602c8d0b1852009e13981cf096a062c40f40258026006c09c802515a209842f9848f0eb62b8402c8aa706122a2a012c013001e04e4162801b004e009456b836715dd0096009801b0272009415e82b705aa00b2012c01b0049009e007801b004e004c02c800f02720b1400d82bd056e0b540178029067100be09c802d81862b62013c139058a2bd4012c67115b1006e0108013001e009c0f681bf00360af40a08147029606b401d802d004a04a40178171006a00e401e810d162d00f600b824b070e28b2012c00f004a347c5ae801703fd0096007801303da06fc0a082bd083e00f41ea802516ee092c53d403d9a7e049c0678d40807706fc0a381ed083e3674213812900c600ba016c013001e006c0138021083e2b8c57883d515f1009e009800f08fa07b40df84c3057a0b1c0a081ad005a009c0218039007628a46188041163900ee513824b163500b6007847d0986033457140278026003c23e84c3004d00a61c88aa88043004c007803b058a00a40108073199206a41bc8ce9168e07bc66d40219992004c007803b058a00a401e8021005a004c65b8cbf013a2cf201ec03d008a333c06f8b3e808b00ec00780130b8e0a5c162805a807b003c009819b0b8e0a5c5438309154500860108ac0805300ec009800f03da06fc09482c9028e052c0b8802f00520e4c2354029801e004c0df81ed035a052c0a3803b025205c4017803502820af401e8029158500f6007801300360b1420f803d0072306c61180bd162500be163823f005d00f6007848907b62a1c563828f159d00ee6648013001e107c01d803d0066337c65d801304fa15b466d403d999200ec66f819b0026146465d403b801e00ec213858f0336024c564403b802606fc0a081ed035a0b1c15e803d0076010e0ed8655073a1dac053403d8026009c007403b80da2b2201ac39501b6075c053402783da0b1c0218081037e052c0a3820f083e009c14a818d04da13240b8849d0436136a016ccdb07ae33a2010cac707ae2b3200dc11900e1004e0098bd90036004c0108a9b177e099c5e6402788fa107c08580350211004e009801b82d2003a009c01b0026344200dc01302be01e2009c01b005a00ec009802715da00f400c8017187201f41c78054807b093c2dd85d3076200c40a8816104fe07741dc832902c9009e009803b00362bb401e8017004e049201ec09f006200f41dc8c39065201f40b2403d807a34b41208a6a807b2bac01e89f48027004c00d802d008a00ec02487730096015653582451a4d012e3b982510cd20a442b2800f091203d424081dd01f20b9469880b302fd01263b98261004f2bb4696802714d501163b983388077004c00d8cf4805b334c00dc01b053a006c016801302aa012423b403589e2056a00dc013006a006c01d824d19fd00ee01a801b049a003c240801b02aa0b64152403588aa))) (q (ReplayFast.packedGroup 6 0x54528401b94a212040288b468023000c16c803f002233b400d8b788023009c2ff863d04f600c42d88189065a004403087cf0282138c08a813b067a054c036402d804600960048b4719a6332400f80aa801b008c0048cb3196e32d4006848500a22cf2006c009196a32cc16c8003000e00fc6608cbf006e055c59e4007800e000a004c0230012000c0128b3f199e00340168cc6801b000c022817b005235bc0138b3f001600340258199183232cc023875b198900b6001800503fa02b2011c00b0006001403280ac8027013400140098016000c002800900ca007452a400b8026000c00280ad0016014c01787471aaa0fac506400b80060014056801d0046002c50a82c500060074002828d0065008e0018005015a000c014802f0e8e35541f580311436000c0b18a0c802700040058003000a02b45ef8013058a000c0028bad09fe00ca009c00100060014056800317ca2eb40d2805f142500060058003000a02b401f8023002600045f58bf3058a2fd2000cbcd0026006450d80030016008c0008013005a12141118b0c805b0014056803f17ae2f6c0418bdc802700b4009800300722ee40208ba6807300b4000800300722ea45e381cb160900e6001800b005a00ec240801900d6285401c8a0c8077008c00c8a18805b00640018005015a00fc50e400180060014056803f007600b40008bb6805b008c01e803b17660b145da4001804600ec0168001176500b602b830500160de40218003000a02b4011800b007e00b2021c003004e096402189d100aa0fcc16a8271056e0c4410082bd03420ebc02740578076004c5d3403b8046004c0058003000a02b401f802d00762ef45e28bc1058a2f0c020c0cf160500ee0018005015a00fc005802300762fac5f982c500ee2fd201dc003000a02b401f800b004600b40138259007600f60058019142900ee0018005015a00fc0058023005a00e401d8485058a01a4212837906aa01bc02c8b908077006450d403984f600bc6aa80450cda010c3ec852b034a0874188847504e200f2016cbcb17a62f3c00082c506f20e640a48bd08047000c00280ad00521d1c03e8bb080370b640178157044600ec20980628027004c00d8003000a02b4001841904be00fc02187d9004600b450d8a0f143a044c4fd402d805e3554014874702361eb4096401b8016009c54c83411615004e12f8003001600140568013175e0b3c019401380062c340ab8005015a066402b8013141d00660018005015a005e00e8002802701d4508400b8016000e00780031946007c59c4011805a10f2001c0030022006417583e7008100460018013004e17fc6508a47182602843fb8c9d05aa19cc0084013802632b401380451b02005c54a80eb1739005e0018243196201fc0608ab48027000c12f8481004e01fc55c8ab700ce27ca001cca7192a004c0018ca08027006415e82b703da0b5464e80131956017465040138032106c17582bd03da327415c8379056e0b5465088371672004c4f98abf04fe0b142308cac8027005c1e68087195d000e00c800300e63272001cb390036000c0098085058a2aec52280170561000e00c82eb02d2106c0208cad00060c9c5d080711415006e00c801b05d605a420d8041195a000c03d401b8072006c2278a4880e706fc0a081ed057a10841758b39157a092c523406d88ea01ca02ac03708960b8a026c01d14a1002e0058006808301040028ca0808301540268041000a107c13e80270cfe172a02ac04d0082001420f8cad08360204652404d800a106c6558041000a3284208827d004e01b42ff804d0b9501062108005181a107c65680550486327c64981cf00822e6a02ac41b0842001464b80270bfe326c02a817b083e32b464c8a43050618f416a82bb06f21c8c5cd4087858a32b2042ccad064e013a008c0110fd1002e005831a8103002c110407d80160dda03dc00b040d01e600581c480ef002c04a4075801606f2028c00b00a101ce00580e680e3002c0d7406f8016045a036c00b04a901ae00580f880cf002c172406580160b5a031c00b01610186005817280bf002c11c405d8016030a02dc00b01e5015e005836480ab002c2514053801612aa027c00b0255012e00583088093002c17c4045801609a2021c00b04c501060058228807b002c236403b8822088a01cc00b01f900d600581aa8067002c0ea403180160a42017c00b04a100b63a3802980160992013c00b04c1007600582128027002c28c400f801600c2006cb3f06822b0a005c00f0016009c00e8c9d001a02b41cf81bf03da2af40a082bd04962ce2007c00f00162e8a007c0290026002c00780268053094c009800b004e0ca43cd800d015a01ac0548abd0976304a009c7810017004c01380050016066a009c02f003a009c0148581005a0284009811b000a002c019803500e205e201acc4b1a96073c2e18bec80670074014811b030a1eec0f580e4805f007401380290b0200b405080130bfe01643fb83990fd20b5400082790686004465d8d09056a341a016c005004e002c3cb4013800a009c0058745003a00a42c0848f0be6004c0bc875b0ecd004e002802700160074014858107ca00b40098138805b0f640134029800a096c013c2090ee6001401f80a4803b114c540801d148e0096002800a803b00740028208803b00741044023884a) (q (ReplayFast.packedGroup 3 0x9c2ac802f1aba28344598a5b116e29644ff87cf00f207a43b2805b023a0f241bd834705da0bca006c00d1799003e01a8006801b332400180070002003c00f80d114010006004800d0002334a005c2530015004612f800a80030194000400d801a0084001400d8012330c001800518e201945e3400b800e0034005800900220194001803f001232d466081c1167900460018065053a0074527400d800e008c0068cc5004a0024001803f199e333443f8193167d0036011800919a6001c0068023000600fc00582d90056005402487d9006200b400d8011168a33940898ce2805b002c0038023001a0b6401680318006) (ReplayFast.packedGroup 2 0x2001c01180130046000c003803f001200145278cd901922d02002c0030046002c00c8005036e27fa005c023199100160028a33007e296a000c0010266002c0088b788017002c00a8485001e001c0068001002e01444ff4015801e001c001800d0002005c01f80290e8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21204 : (runProg 6 (evenMask 217) (s21204,get4 s21204 0) p21204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h54 h55 h57 h67 h69 h74 h75 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21204 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1559 96),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2482 112),Z7404,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5836,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1824,(R (R (R Z6877 u54 54) u68 68) u118 118),Z1824,Z1824⟩,⟨(R u113 Z2927 113),(R (R Z7547 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3870⟩,⟨⟨Z927,(R Z6140 u71 71),Z927,Z927⟩,⟨(R u112 Z2070 112),(R (R Z7038 u71 71) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,Z7751,Z3115,Z3115⟩,Z4816⟩,⟨⟨Z1307,(R Z6512 u89 89),Z1307,Z1307⟩,⟨Z2312,(R Z7188 u74 74),Z2312,Z2312⟩,Z3395,Z5236⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5658,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1607 96),(R (R Z6782 u68 68) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2558 113),(R Z7441 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3706⟩,⟨⟨Z660,(R (R Z5958 u68 68) u71 71),Z660,Z660⟩,⟨Z1881,Z6932,Z1881,Z1881⟩,⟨Z2990,(R (R (R (R Z7600 u54 54) u83 83) u99 99) u118 118),Z2990,Z2990⟩,Z4119⟩,⟨⟨Z999,(R Z6194 u74 74),Z999,Z999⟩,⟨Z2136,(R Z7080 u71 71),Z2136,Z2136⟩,⟨(R Z3184 u54 54),(R (R (R Z7790 u54 54) u99 99) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4971⟩,⟨⟨Z1369,(R Z6572 u99 99),Z1369,Z1369⟩,⟨Z2343,(R (R Z7221 u74 74) u83 83),Z2343,Z2343⟩,Z3456,Z5291⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5705,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1654 96),(R Z6805 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2672,Z7471,Z2672,Z2672⟩,Z3765⟩,⟨⟨(R Z719 u74 74),(R Z6002 u68 68),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1946,(R Z6982 u89 89),Z1946,Z1946⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7696 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4299⟩,⟨⟨Z1095,(R (R Z6330 u54 54) u118 118),Z1095,Z1095⟩,⟨(R Z2188 u74 74),(R (R Z7120 u71 71) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7826 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5075⟩,⟨⟨(R u96 Z1451 96),Z6618,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2386 112),(R Z7254 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3510,Z5362⟩⟩,⟨⟨⟨Z357,Z5776,Z357,Z357⟩,⟨Z1750,(R (R Z6848 u68 68) u99 99),Z1750,Z1750⟩,⟨(R u55 Z2796 55),(R Z7499 u83 83),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3830⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6082 u54 54) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u55 Z1996 55),(R Z7002 u99 99),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3051,(R Z7720 u89 89),Z3051,Z3051⟩,Z4547⟩,⟨⟨(R u32 Z1218 32),(R Z6418 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2254 48),(R (R Z7143 u71 71) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326,Z5152⟩,⟨⟨(R u32 Z1521 32),(R (R Z6680 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7273 u54 54) u74 74) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3614,Z5480⟩⟩⟩,⟨⟨⟨⟨Z159,Z5581,Z159,Z159⟩,⟨(R u32 Z1576 32),(R (R Z6750 u68 68) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2487 112),Z7410,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3665⟩,⟨⟨Z591,Z5852,Z591,Z591⟩,⟨Z1856,(R Z6891 u71 71),Z1856,Z1856⟩,⟨Z2946,Z7556,Z2946,Z2946⟩,Z3877⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R (R Z6150 u54 54) u71 71) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z2105 u9 9),(R (R Z7046 u71 71) u74 74),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3141,(R (R Z7761 u54 54) u118 118),Z3141,Z3141⟩,Z4854⟩,⟨⟨Z1327,(R Z6528 u89 89),Z1327,Z1327⟩,⟨Z2316,(R (R Z7193 u74 74) u99 99),Z2316,Z2316⟩,Z3415,Z5258⟩⟩,⟨⟨⟨Z256,Z5679,Z256,Z256⟩,⟨(R u32 Z1642 32),(R (R (R Z6788 u54 54) u68 68) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2628,(R (R Z7448 u54 54) u118 118),Z2628,Z2628⟩,Z3719⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5969 u68 68),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1892,Z6940,Z1892,Z1892⟩,⟨Z2995,(R Z7615 u83 83),Z2995,Z2995⟩,Z4143⟩,⟨⟨Z1030,(R Z6210 u74 74),Z1030,Z1030⟩,⟨Z2145,(R Z7087 u71 71),Z2145,Z2145⟩,⟨Z3211,Z7800,Z3211,Z3211⟩,Z5053⟩,⟨⟨(R u75 Z1405 75),(R Z6580 u99 99),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2351 48),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488,Z5304⟩⟩,⟨⟨⟨Z309,Z5727,Z309,Z309⟩,⟨(R u96 Z1658 96),(R (R Z6816 u68 68) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2676,Z7478,Z2676,Z2676⟩,Z3773⟩,⟨⟨Z724,(R Z6020 u68 68),Z724,Z724⟩,⟨Z1955,(R (R (R Z6987 u54 54) u89 89) u118 118),Z1955,Z1955⟩,⟨Z3034,(R (R (R (R Z7700 u54 54) u89 89) u99 99) u118 118),Z3034,Z3034⟩,Z4335⟩,⟨⟨(R u85 Z1124 85),(R Z6360 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2200,(R (R Z7125 u71 71) u89 89),Z2200,Z2200⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7846 u54 54) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5104⟩,⟨⟨Z1472,Z6632,Z1472,Z1472⟩,⟨(R u48 Z2402 48),(R (R Z7258 u74 74) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3533,Z5376⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5813,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6857 u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u55 Z2803 55),(R Z7521 u89 89),(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3852⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6110 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2030,(R Z7008 u99 99),Z2030,Z2030⟩,⟨Z3077,(R (R (R Z7725 u54 54) u89 89) u118 118),Z3077,Z3077⟩,Z4667⟩,⟨⟨(R u96 Z1232 96),(R Z6426 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7147 u54 54) u71 71) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3333,Z5184⟩,⟨⟨(R u32 Z1531 32),(R (R Z6688 u54 54) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2466 48),(R Z7280 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3619,Z5526⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5586,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1582 32),(R (R Z6756 u68 68) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2508 113),(R Z7416 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩,⟨⟨Z622,Z5865,Z622,Z622⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R (R Z6896 u54 54) u71 71) u118 118),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2965,Z7566,Z2965,Z2965⟩,Z3881⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z6166 u71 71),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2110,(R Z7068 u71 71),Z2110,Z2110⟩,⟨(R Z3153 u117 117),(R (R (R Z7771 u54 54) u99 99) u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4882⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z6544,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2332,(R Z7199 u74 74),Z2332,Z2332⟩,Z3433,Z5264⟩⟩,⟨⟨⟨Z263,Z5692,Z263,Z263⟩,⟨(R u96 Z1646 96),(R (R Z6793 u68 68) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2648,(R (R (R Z7456 u54 54) u99 99) u118 118),Z2648,Z2648⟩,Z3756⟩,⟨⟨Z677,(R (R Z5978 u68 68) u83 83),Z677,Z677⟩,⟨Z1897,Z6953,Z1897,Z1897⟩,⟨Z2999,(R (R (R Z7626 u54 54) u83 83) u118 118),Z2999,Z2999⟩,Z4167⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R Z6230 u74 74),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨Z2162,(R Z7092 u71 71),Z2162,Z2162⟩,⟨Z3249,(R (R Z7810 u54 54) u118 118),Z3249,Z3249⟩,Z5062⟩,⟨⟨(R u32 Z1425 32),(R Z6592 u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2361 48),(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3496,Z5332⟩⟩,⟨⟨⟨Z320,Z5743,Z320,Z320⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6832 u68 68) u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,Z7486,Z2680,Z2680⟩,Z3800⟩,⟨⟨(R Z746 u11 11),(R Z6050 u83 83),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1974 u118 118),(R Z6992 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3043,(R Z7705 u89 89),Z3043,Z3043⟩,Z4463⟩,⟨⟨(R Z1147 u118 118),(R (R Z6384 u54 54) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2215 u11 11),(R Z7131 u71 71),(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3318,Z5126⟩,⟨⟨(R Z1490 u21 21),Z6644,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2407 48),(R (R Z7263 u74 74) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3559,Z5393⟩⟩,⟨⟨⟨Z472,Z5825,Z472,Z472⟩,⟨Z1770,(R Z6863 u68 68),Z1770,Z1770⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z7531 u99 99),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,Z3859⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6126 u71 71) u89 89),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u48 Z2045 48),(R (R Z7017 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3082,(R (R (R Z7736 u54 54) u99 99) u118 118),Z3082,Z3082⟩,Z4751⟩,⟨⟨(R u96 Z1241 96),(R Z6440 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7153 u54 54) u71 71) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3351,Z5197⟩,⟨⟨(R u32 Z1535 32),Z6712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7286 u54 54) u74 74) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3637,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5624,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1602 96),(R (R Z6761 u68 68) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2551 113),(R (R Z7435 u89 89) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3699⟩,⟨⟨Z634,Z5872,Z634,Z634⟩,⟨Z1871,(R Z6911 u74 74),Z1871,Z1871⟩,⟨Z2984,(R Z7590 u83 83),Z2984,Z2984⟩,Z3979⟩,⟨⟨Z991,(R (R Z6182 u74 74) u83 83),Z991,Z991⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7075 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3158,(R (R (R Z7782 u54 54) u99 99) u118 118),Z3158,Z3158⟩,Z4916⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R (R Z6551 u54 54) u118 118),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2339,(R (R (R Z7210 u54 54) u74 74) u118 118),Z2339,Z2339⟩,Z3439,Z5269⟩⟩,⟨⟨⟨Z293,Z5701,Z293,Z293⟩,⟨(R u96 Z1650 96),(R Z6799 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2662,(R (R Z7463 u54 54) u118 118),Z2662,Z2662⟩,Z3761⟩,⟨⟨Z689,(R Z5990 u68 68),Z689,Z689⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6962 u83 83) u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z3018,(R Z7691 u89 89),Z3018,Z3018⟩,Z4187⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6314 u99 99),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2176,(R (R (R (R Z7102 u54 54) u71 71) u83 83) u118 118),Z2176,Z2176⟩,⟨(R Z3261 u119 119),(R (R Z7818 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z5069⟩,⟨⟨(R u32 Z1432 32),(R Z6600 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2375 112),(R (R Z7248 u74 74) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3503,Z5345⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5764,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z6837 u68 68) u89 89),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u55 Z2789 55),(R Z7493 u83 83),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3824⟩,⟨⟨(R u75 Z763 75),Z6070,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u55 Z1989 55),(R (R Z6996 u54 54) u118 118),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3047,(R Z7711 u89 89),Z3047,Z3047⟩,Z4507⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R Z6408 u83 83) u89 89),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u48 Z2243 48),(R (R Z7138 u71 71) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3322,Z5145⟩,⟨⟨(R u85 Z1507 85),Z6664,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2429 112),(R (R (R Z7267 u54 54) u74 74) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589,Z5414⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5831,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z6869 u54 54) u68 68) u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7541 u54 54) u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3864⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z6136 u71 71) u99 99),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u112 Z2058 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3108,Z7746,Z3108,Z3108⟩,Z4774⟩,⟨⟨(R Z1275 u9 9),(R Z6502 u89 89),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2295,(R (R (R Z7164 u54 54) u71 71) u118 118),Z2295,Z2295⟩,Z3378,Z5223⟩,⟨⟨(R u96 Z1549 96),(R Z6729 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2478 112),(R Z7400 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644,Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5576,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1560 96),(R (R Z6742 u68 68) u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2483 112),(R (R Z7406 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3654⟩,⟨⟨Z565,Z5837,Z565,Z565⟩,⟨Z1828,(R Z6886 u71 71),Z1828,Z1828⟩,⟨(R u113 Z2930 113),Z7550,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3872⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6142 u71 71),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u112 Z2071 112),(R (R Z7043 u71 71) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3121,Z7752,Z3121,Z3121⟩,Z4818⟩,⟨⟨Z1315,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1315,Z1315⟩,⟨Z2313,(R (R Z7189 u74 74) u83 83),Z2313,Z2313⟩,Z3397,Z5240⟩⟩,⟨⟨⟨Z247,Z5668,Z247,Z247⟩,⟨(R u32 Z1628 32),(R (R Z6784 u68 68) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2574 u118 118),(R Z7442 u89 89),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3708⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z5960 u68 68) u71 71),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1885,(R Z6935 u89 89),Z1885,Z1885⟩,⟨Z2991,(R (R (R Z7607 u54 54) u83 83) u118 118),Z2991,Z2991⟩,Z4123⟩,⟨⟨Z1005,(R (R Z6198 u74 74) u99 99),Z1005,Z1005⟩,⟨Z2142,(R (R Z7082 u71 71) u83 83),Z2142,Z2142⟩,⟨(R Z3205 u118 118),(R Z7796 u99 99),(R Z3205 u118 118),(R Z3205 u118 118)⟩,Z5001⟩,⟨⟨Z1371,(R Z6574 u99 99),Z1371,Z1371⟩,⟨Z2344,(R (R (R (R Z7222 u54 54) u74 74) u83 83) u118 118),Z2344,Z2344⟩,Z3460,Z5293⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5706,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1655 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2673,Z7473,Z2673,Z2673⟩,Z3767⟩,⟨⟨(R Z720 u74 74),(R Z6006 u68 68),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1948 u54 54),(R (R Z6983 u89 89) u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3028,(R (R Z7697 u89 89) u99 99),Z3028,Z3028⟩,Z4303⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z6332 u54 54) u118 118),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2189,(R (R Z7121 u71 71) u89 89),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7834 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5083⟩,⟨⟨(R u96 Z1452 96),Z6624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R Z7255 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3512,Z5368⟩⟩,⟨⟨⟨Z377,Z5778,Z377,Z377⟩,⟨Z1752,(R (R Z6850 u68 68) u99 99),Z1752,Z1752⟩,⟨(R u55 Z2797 55),(R Z7500 u83 83),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3842⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6084 u54 54) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R (R Z7004 u54 54) u99 99) u118 118),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z3052,(R Z7721 u89 89),Z3052,Z3052⟩,Z4575⟩,⟨⟨(R u32 Z1219 32),(R Z6420 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2255 48),(R (R Z7144 u71 71) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3327,Z5164⟩,⟨⟨(R u32 Z1522 32),(R (R Z6682 u54 54) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2436 112),(R Z7275 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3615,Z5505⟩⟩⟩,⟨⟨⟨⟨Z160,Z5583,Z160,Z160⟩,⟨(R u32 Z1578 32),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2500 49),(R (R Z7412 u83 83) u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3668⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5857,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1858,(R (R Z6892 u71 71) u99 99),Z1858,Z1858⟩,⟨Z2958,(R (R Z7558 u54 54) u118 118),Z2958,Z2958⟩,Z3878⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6158 u71 71),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7047 u71 71) u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3147,(R (R Z7762 u54 54) u118 118),Z3147,Z3147⟩,Z4860⟩,⟨⟨Z1333,(R Z6532 u89 89),Z1333,Z1333⟩,⟨Z2319,(R Z7195 u74 74),Z2319,Z2319⟩,Z3417,Z5261⟩⟩,⟨⟨⟨Z257,Z5681,Z257,Z257⟩,⟨(R u96 Z1643 96),(R Z6790 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,Z7451,Z2645,Z2645⟩,Z3724⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5970 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1893,(R (R Z6941 u54 54) u118 118),Z1893,Z1893⟩,⟨Z2996,(R (R (R Z7618 u54 54) u83 83) u118 118),Z2996,Z2996⟩,Z4147⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R (R Z6214 u54 54) u74 74) u118 118),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z2146,(R Z7088 u71 71),Z2146,Z2146⟩,⟨(R u55 Z3222 55),Z7801,(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z5058⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R (R Z6582 u54 54) u99 99) u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3489,Z5305⟩⟩,⟨⟨⟨Z310,Z5730,Z310,Z310⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6829 u68 68) u89 89),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2677,(R (R Z7480 u54 54) u118 118),Z2677,Z2677⟩,Z3774⟩,⟨⟨Z738,(R Z6024 u68 68),Z738,Z738⟩,⟨Z1957,(R Z6989 u89 89),Z1957,Z1957⟩,⟨Z3035,(R (R Z7702 u89 89) u99 99),Z3035,Z3035⟩,Z4343⟩,⟨⟨(R u85 Z1126 85),(R Z6366 u99 99),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2203,(R (R Z7128 u71 71) u99 99),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7847 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5120⟩,⟨⟨Z1473,(R (R Z6634 u54 54) u118 118),Z1473,Z1473⟩,⟨(R u48 Z2404 48),(R (R Z7259 u74 74) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3534,Z5378⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5815,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z6858 u54 54) u68 68) u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u55 Z2807 55),Z7525,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3854⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6114 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2039 48),Z7010,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3078,Z3078⟩,Z4671⟩,⟨⟨(R u96 Z1235 96),(R Z6428 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2269 112),(R Z7149 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3335,Z5185⟩,⟨⟨(R u32 Z1532 32),Z6704,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2467 48),(R Z7282 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3620,Z5529⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5597,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1599 96),(R (R Z6757 u68 68) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2512 113),(R (R (R Z7418 u54 54) u83 83) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3677⟩,⟨⟨Z626,Z5869,Z626,Z626⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z6898 u71 71),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7578 u83 83) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3883⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6168 u71 71),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2115,(R (R Z7071 u71 71) u89 89),Z2115,Z2115⟩,⟨(R Z3155 u117 117),(R Z7774 u99 99),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4900⟩,⟨⟨(R Z1355 u89 89),Z6546,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2335,(R Z7200 u74 74),Z2335,Z2335⟩,Z3434,Z5265⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5694,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1647 96),(R (R Z6795 u68 68) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7458 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3758⟩,⟨⟨Z678,(R (R Z5985 u68 68) u89 89),Z678,Z678⟩,⟨Z1899,(R (R Z6954 u54 54) u118 118),Z1899,Z1899⟩,⟨Z3005,(R (R Z7688 u89 89) u99 99),Z3005,Z3005⟩,Z4171⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z6294,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2164,(R Z7093 u71 71),Z2164,Z2164⟩,⟨Z3250,(R (R Z7811 u54 54) u118 118),Z3250,Z3250⟩,Z5066⟩,⟨⟨(R u32 Z1426 32),(R Z6594 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2362 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3498,Z5336⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5744,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1712,(R (R Z6833 u68 68) u89 89),Z1712,Z1712⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7487,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3820⟩,⟨⟨(R Z747 u11 11),(R Z6052 u83 83),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1976 u118 118),Z6993,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3044,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3044,Z3044⟩,Z4467⟩,⟨⟨Z1148,Z6398,Z1148,Z1148⟩,⟨(R u75 Z2219 75),(R (R (R Z7132 u54 54) u71 71) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3319,Z5137⟩,⟨⟨(R u85 Z1500 85),Z6648,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2408 48),(R (R Z7264 u74 74) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3560,Z5394⟩⟩,⟨⟨⟨Z475,Z5827,Z475,Z475⟩,⟨(R Z1787 u3 3),(R (R (R Z6864 u54 54) u68 68) u118 118),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R (R Z7534 u54 54) u99 99) u118 118),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6128 u71 71) u89 89),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u48 Z2047 48),Z7019,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3101,(R Z7739 u99 99),Z3101,Z3101⟩,Z4757⟩,⟨⟨(R u96 Z1242 96),(R Z6444 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2280 112),(R Z7156 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3357,Z5203⟩,⟨⟨(R u96 Z1546 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2474 112),(R Z7291 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3639,Z5548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5648,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1603 96),(R (R Z6762 u68 68) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2552 113),(R Z7437 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3701⟩,⟨⟨Z638,(R Z5882 u71 71),Z638,Z638⟩,⟨Z1875,(R (R (R Z6912 u54 54) u74 74) u118 118),Z1875,Z1875⟩,⟨Z2985,(R Z7591 u83 83),Z2985,Z2985⟩,Z4051⟩,⟨⟨Z992,(R (R Z6184 u74 74) u83 83),Z992,Z992⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7076 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3180 u54 54),(R Z7784 u99 99),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4926⟩,⟨⟨(R Z1359 u74 74),(R (R Z6552 u54 54) u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2340,(R (R Z7217 u74 74) u83 83),Z2340,Z2340⟩,Z3445,Z5272⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5702,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1651 96),(R Z6800 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2664,Z7467,Z2664,Z2664⟩,Z3762⟩,⟨⟨Z695,(R (R Z5994 u68 68) u99 99),Z695,Z695⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6965 u83 83),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7692 u54 54) u89 89) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4211⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6318,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2179,(R (R Z7105 u71 71) u83 83),Z2179,Z2179⟩,⟨(R Z3262 u119 119),Z7820,(R Z3262 u119 119),(R Z3262 u119 119)⟩,Z5070⟩,⟨⟨(R u96 Z1444 96),Z6606,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2376 112),(R Z7250 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3505,Z5353⟩⟩,⟨⟨⟨Z353,Z5767,Z353,Z353⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6838 u68 68) u89 89),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u55 Z2790 55),(R Z7494 u83 83),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3825⟩,⟨⟨Z766,Z6074,Z766,Z766⟩,⟨Z1990,Z6998,Z1990,Z1990⟩,⟨Z3048,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3048,Z3048⟩,Z4511⟩,⟨⟨(R u32 Z1209 32),(R Z6410 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2247 48),(R (R Z7139 u71 71) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3323,Z5146⟩,⟨⟨(R u85 Z1512 85),Z6668,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2430 112),(R Z7269 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3593,Z5416⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5832,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1818,(R Z6872 u68 68),Z1818,Z1818⟩,⟨(R Z2892 u118 118),Z7544,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3866⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z6137 u71 71),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u112 Z2061 112),(R (R Z7030 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3109,Z7747,Z3109,Z3109⟩,Z4776⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z6504 u89 89),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2303,(R (R (R Z7165 u54 54) u71 71) u118 118),Z2303,Z2303⟩,Z3384,Z5224⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z6731 u68 68) u71 71) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2479 112),Z7401,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3645,Z5563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5577,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R (R (R (R Z6743 u54 54) u68 68) u71 71) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2484 112),Z7408,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3656⟩,⟨⟨(R Z588 u11 11),Z5848,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1834,(R Z6887 u71 71),Z1834,Z1834⟩,⟨(R u113 Z2933 113),Z7551,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩,⟨⟨(R Z931 u81 81),(R Z6144 u71 71),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2083,(R (R (R Z7044 u71 71) u74 74) u99 99),Z2083,Z2083⟩,⟨(R Z3126 u57 57),(R (R Z7754 u54 54) u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4831⟩,⟨⟨Z1316,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1316,Z1316⟩,⟨Z2314,(R (R Z7191 u74 74) u89 89),Z2314,Z2314⟩,Z3399,Z5242⟩⟩,⟨⟨⟨Z249,Z5669,Z249,Z249⟩,⟨(R u32 Z1633 32),(R Z6786 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2603 113),(R Z7443 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z5962 u68 68) u74 74),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1887,Z6936,Z1887,Z1887⟩,⟨Z2993,(R Z7612 u83 83),Z2993,Z2993⟩,Z4131⟩,⟨⟨Z1015,(R Z6202 u74 74),Z1015,Z1015⟩,⟨Z2143,(R (R Z7084 u71 71) u89 89),Z2143,Z2143⟩,⟨(R Z3208 u118 118),Z7797,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5007⟩,⟨⟨Z1375,(R Z6576 u99 99),Z1375,Z1375⟩,⟨Z2345,(R (R Z7224 u74 74) u83 83),Z2345,Z2345⟩,Z3463,Z5298⟩⟩,⟨⟨⟨Z303,Z5707,Z303,Z303⟩,⟨(R u96 Z1656 96),(R (R Z6812 u68 68) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2674,(R (R Z7474 u54 54) u118 118),Z2674,Z2674⟩,Z3769⟩,⟨⟨Z721,(R Z6008 u68 68),Z721,Z721⟩,⟨(R Z1950 u54 54),(R Z6984 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3031,(R (R Z7698 u89 89) u99 99),Z3031,Z3031⟩,Z4319⟩,⟨⟨(R Z1121 u54 54),Z6344,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2191,(R (R Z7122 u71 71) u89 89),Z2191,Z2191⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7836 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5097⟩,⟨⟨(R u96 Z1457 96),Z6628,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2389 112),(R Z7256 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3515,Z5374⟩⟩,⟨⟨⟨Z378,Z5785,Z378,Z378⟩,⟨Z1755,(R (R (R (R Z6851 u54 54) u68 68) u99 99) u118 118),Z1755,Z1755⟩,⟨(R u55 Z2801 55),(R Z7514 u89 89),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3847⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6100,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z7006 u99 99),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z3054,(R Z7722 u89 89),Z3054,Z3054⟩,Z4579⟩,⟨⟨(R u32 Z1221 32),(R Z6422 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2259 48),(R Z7145 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3328,Z5173⟩,⟨⟨(R u32 Z1523 32),(R (R Z6684 u54 54) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2457 48),(R Z7276 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3616,Z5513⟩⟩⟩,⟨⟨⟨⟨Z161,Z5584,Z161,Z161⟩,⟨(R u32 Z1579 32),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7413 u83 83),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3670⟩,⟨⟨Z618,Z5860,Z618,Z618⟩,⟨(R Z1865 u99 99),(R Z6893 u71 71),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2959,(R (R Z7559 u54 54) u118 118),Z2959,Z2959⟩,Z3879⟩,⟨⟨Z941,(R Z6160 u71 71),Z941,Z941⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R (R Z7048 u54 54) u71 71) u74 74) u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3150,Z7768,Z3150,Z3150⟩,Z4875⟩,⟨⟨Z1348,(R Z6534 u99 99),Z1348,Z1348⟩,⟨Z2326,(R Z7196 u74 74),Z2326,Z2326⟩,Z3418,Z5262⟩⟩,⟨⟨⟨Z261,Z5683,Z261,Z261⟩,⟨(R u96 Z1644 96),(R Z6791 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2646,(R Z7454 u99 99),Z2646,Z2646⟩,Z3735⟩,⟨⟨Z671,(R Z5971 u68 68),Z671,Z671⟩,⟨Z1894,Z6943,Z1894,Z1894⟩,⟨Z2997,(R (R (R Z7624 u54 54) u83 83) u118 118),Z2997,Z2997⟩,Z4155⟩,⟨⟨(R Z1037 u83 83),(R (R (R Z6216 u54 54) u74 74) u118 118),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z2156,(R Z7089 u71 71),Z2156,Z2156⟩,⟨(R u55 Z3228 55),(R (R Z7803 u54 54) u118 118),(R u55 Z3228 55),(R u55 Z3228 55)⟩,Z5060⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6584 u54 54) u99 99) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2359 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3493,Z5306⟩⟩,⟨⟨⟨Z314,Z5731,Z314,Z314⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6830 u68 68) u89 89) u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R (R Z7481 u54 54) u118 118),Z2678,Z2678⟩,Z3794⟩,⟨⟨Z739,(R Z6030 u71 71),Z739,Z739⟩,⟨Z1959,(R Z6990 u89 89),Z1959,Z1959⟩,⟨Z3037,(R (R Z7703 u89 89) u99 99),Z3037,Z3037⟩,Z4363⟩,⟨⟨(R u85 Z1127 85),Z6370,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2212 u11 11),(R Z7129 u71 71),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7848 u54 54) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5122⟩,⟨⟨Z1479,(R (R Z6636 u54 54) u118 118),Z1479,Z1479⟩,⟨(R u48 Z2405 48),(R (R (R (R Z7260 u54 54) u74 74) u99 99) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3553,Z5381⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5816,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6861 u68 68),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7526 u54 54) u118 118),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3855⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6118 u71 71) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2041 48),(R (R Z7011 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3080,(R Z7731 u89 89),Z3080,Z3080⟩,Z4711⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z6430 u54 54) u83 83) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2273 112),(R Z7150 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3337,Z5186⟩,⟨⟨(R u32 Z1533 32),Z6708,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7284 u54 54) u74 74) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632,Z5537⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5603,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1600 96),(R (R Z6758 u68 68) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7421 u83 83),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3679⟩,⟨⟨Z627,Z5870,Z627,Z627⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z6904 u74 74) u83 83),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3885⟩,⟨⟨Z989,(R Z6174 u74 74),Z989,Z989⟩,⟨Z2121,(R Z7072 u71 71),Z2121,Z2121⟩,⟨(R Z3156 u117 117),(R (R (R Z7777 u54 54) u99 99) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4904⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6549 u54 54) u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2336,(R Z7201 u74 74),Z2336,Z2336⟩,Z3436,Z5266⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5697,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1648 96),(R Z6796 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7459 u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3759⟩,⟨⟨Z679,(R (R Z5986 u68 68) u89 89),Z679,Z679⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6960 u83 83) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z3006,(R Z7689 u89 89),Z3006,Z3006⟩,Z4179⟩,⟨⟨(R Z1041 u68 68),(R Z6298 u83 83),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2167,(R Z7094 u71 71),Z2167,Z2167⟩,⟨Z3256,Z7815,Z3256,Z3256⟩,Z5067⟩,⟨⟨(R u32 Z1430 32),(R Z6596 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2363 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3500,Z5337⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5745,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1723,(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),Z1723,Z1723⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7488,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3821⟩,⟨⟨(R Z749 u11 11),(R Z6058 u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1977,Z6994,Z1977,Z1977⟩,⟨Z3045,(R Z7709 u89 89),Z3045,Z3045⟩,Z4499⟩,⟨⟨(R u55 Z1155 55),Z6400,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u75 Z2231 75),(R Z7134 u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3320,Z5143⟩,⟨⟨(R u85 Z1501 85),Z6652,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2411 48),(R Z7265 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3561,Z5404⟩⟩,⟨⟨⟨Z478,Z5828,Z478,Z478⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6866 u68 68),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2840,Z7539,Z2840,Z2840⟩,Z3861⟩,⟨⟨Z883,(R Z6130 u71 71),Z883,Z883⟩,⟨(R u48 Z2048 48),(R (R Z7022 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3104,(R (R Z7743 u54 54) u118 118),Z3104,Z3104⟩,Z4763⟩,⟨⟨(R u96 Z1245 96),(R Z6448 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7158 u54 54) u71 71) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3372,Z5211⟩,⟨⟨(R u96 Z1547 96),(R Z6723 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2475 112),(R Z7292 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3641,Z5560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5649,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1605 96),(R (R Z6763 u68 68) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2556 113),(R Z7438 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3703⟩,⟨⟨(R Z640 u9 9),(R Z5887 u74 74),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1879,(R Z6914 u74 74),Z1879,Z1879⟩,⟨Z2988,(R (R (R Z7592 u54 54) u83 83) u118 118),Z2988,Z2988⟩,Z4079⟩,⟨⟨Z993,(R (R Z6190 u74 74) u89 89),Z993,Z993⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z7077 u54 54) u71 71) u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3181,(R (R (R Z7788 u54 54) u99 99) u118 118),Z3181,Z3181⟩,Z4932⟩,⟨⟨Z1360,Z6558,Z1360,Z1360⟩,⟨Z2341,(R (R (R Z7218 u74 74) u83 83) u99 99),Z2341,Z2341⟩,Z3446,Z5288⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5703,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1652 96),(R (R (R Z6801 u54 54) u68 68) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2670,Z7468,Z2670,Z2670⟩,Z3763⟩,⟨⟨Z697,(R (R Z5996 u68 68) u99 99),Z697,Z697⟩,⟨Z1924,(R (R (R Z6966 u54 54) u83 83) u118 118),Z1924,Z1924⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7694 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4235⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6322,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2184 u74 74),(R (R Z7118 u71 71) u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3264,(R (R Z7824 u54 54) u118 118),Z3264,Z3264⟩,Z5071⟩,⟨⟨(R u96 Z1446 96),Z6608,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2378 112),(R Z7251 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506,Z5359⟩⟩,⟨⟨⟨Z354,Z5770,Z354,Z354⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6842 u68 68),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u55 Z2791 55),(R Z7495 u83 83),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3827⟩,⟨⟨Z777,Z6076,Z777,Z777⟩,⟨(R u55 Z1993 55),Z6999,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3049,(R Z7715 u89 89),Z3049,Z3049⟩,Z4527⟩,⟨⟨(R u32 Z1215 32),(R (R Z6414 u83 83) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2248 48),(R (R (R (R Z7140 u54 54) u71 71) u99 99) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3324,Z5147⟩,⟨⟨(R Z1515 u89 89),Z6672,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2432 112),(R Z7270 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3596,Z5453⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z5833,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨Z1821,(R (R (R Z6875 u54 54) u68 68) u118 118),Z1821,Z1821⟩,⟨(R u113 Z2921 113),Z7545,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3868⟩,⟨⟨Z920,(R Z6138 u71 71),Z920,Z920⟩,⟨(R u112 Z2065 112),Z7034,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3113,Z7748,Z3113,Z3113⟩,Z4779⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z6508 u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2304,(R (R (R Z7166 u54 54) u71 71) u118 118),Z2304,Z2304⟩,Z3385,Z5225⟩,⟨⟨(R u96 Z1557 96),(R (R Z6734 u68 68) u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2480 112),(R Z7402 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3647,Z5564⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5580,Z158,Z158⟩,⟨(R u32 Z1575 32),(R (R Z6749 u68 68) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2485 112),Z7409,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3663⟩,⟨⟨(R Z590 u11 11),Z5849,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1844,(R (R Z6890 u71 71) u89 89),Z1844,Z1844⟩,⟨(R u113 Z2936 113),(R (R Z7552 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3875⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6146 u71 71),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z2084,(R (R Z7045 u71 71) u74 74),Z2084,Z2084⟩,⟨(R Z3131 u57 57),(R (R Z7760 u54 54) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4848⟩,⟨⟨Z1317,(R Z6524 u89 89),Z1317,Z1317⟩,⟨Z2315,(R Z7192 u74 74),Z2315,Z2315⟩,Z3412,Z5253⟩⟩,⟨⟨⟨Z251,Z5671,Z251,Z251⟩,⟨(R u32 Z1640 32),(R Z6787 u68 68),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R (R Z2626 u83 83) u99 99) u119 119),Z7446,(R (R (R Z2626 u83 83) u99 99) u119 119),(R (R (R Z2626 u83 83) u99 99) u119 119)⟩,Z3718⟩,⟨⟨(R Z668 u69 69),(R (R Z5964 u68 68) u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1891,(R Z6937 u99 99),Z1891,Z1891⟩,⟨Z2994,(R (R (R Z7613 u54 54) u83 83) u118 118),Z2994,Z2994⟩,Z4139⟩,⟨⟨Z1028,(R Z6206 u74 74),Z1028,Z1028⟩,⟨Z2144,(R Z7085 u71 71),Z2144,Z2144⟩,⟨(R Z3210 u118 118),(R (R Z7798 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5028⟩,⟨⟨(R u75 Z1396 75),(R Z6578 u99 99),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2350 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467,Z5303⟩⟩,⟨⟨⟨Z308,Z5712,Z308,Z308⟩,⟨(R u96 Z1657 96),(R (R (R (R Z6813 u54 54) u68 68) u83 83) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2675,Z7476,Z2675,Z2675⟩,Z3771⟩,⟨⟨(R Z723 u74 74),(R (R (R Z6012 u54 54) u68 68) u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1951,(R Z6985 u89 89),Z1951,Z1951⟩,⟨Z3032,(R (R Z7699 u89 89) u99 99),Z3032,Z3032⟩,Z4327⟩,⟨⟨(R u85 Z1122 85),Z6348,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2197,(R (R (R (R Z7123 u54 54) u71 71) u89 89) u118 118),Z2197,Z2197⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7842,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5102⟩,⟨⟨Z1466,Z6630,Z1466,Z1466⟩,⟨Z2401,(R (R Z7257 u74 74) u99 99),Z2401,Z2401⟩,Z3528,Z5375⟩⟩,⟨⟨⟨Z379,Z5787,Z379,Z379⟩,⟨(R Z1759 u97 97),(R (R Z6854 u68 68) u99 99),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u55 Z2802 55),(R (R (R Z7517 u54 54) u89 89) u118 118),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3849⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6102 u71 71) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),(R Z7007 u99 99),(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,⟨Z3075,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3075,Z3075⟩,Z4645⟩,⟨⟨(R u96 Z1229 96),(R Z6424 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2260 48),(R Z7146 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3331,Z5183⟩,⟨⟨(R u32 Z1530 32),(R (R Z6686 u54 54) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7278 u54 54) u74 74) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618,Z5524⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5585,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1580 32),(R (R (R Z6755 u68 68) u74 74) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2506 113),(R (R Z7414 u83 83) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩,⟨⟨Z621,Z5861,Z621,Z621⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z6895 u71 71),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2962,(R (R Z7560 u54 54) u118 118),Z2962,Z2962⟩,Z3880⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6164 u71 71),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7050 u71 71) u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3152 u117 117),(R Z7770 u99 99),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4880⟩,⟨⟨Z1351,Z6542,Z1351,Z1351⟩,⟨Z2329,(R (R (R Z7197 u54 54) u74 74) u118 118),Z2329,Z2329⟩,Z3420,Z5263⟩⟩,⟨⟨⟨Z262,Z5684,Z262,Z262⟩,⟨(R u96 Z1645 96),(R Z6792 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2647,(R Z7455 u99 99),Z2647,Z2647⟩,Z3739⟩,⟨⟨Z676,(R Z5974 u68 68),Z676,Z676⟩,⟨Z1896,(R Z6946 u83 83),Z1896,Z1896⟩,⟨Z2998,(R (R (R Z7625 u54 54) u83 83) u118 118),Z2998,Z2998⟩,Z4163⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R Z6222 u74 74),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z2159,(R (R (R Z7090 u54 54) u71 71) u118 118),Z2159,Z2159⟩,⟨Z3234,(R (R Z7809 u54 54) u118 118),Z3234,Z3234⟩,Z5061⟩,⟨⟨(R u32 Z1420 32),(R Z6590 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2360 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3495,Z5330⟩⟩,⟨⟨⟨Z316,Z5733,Z316,Z316⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6831 u68 68) u89 89),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2679,(R (R Z7482 u54 54) u118 118),Z2679,Z2679⟩,Z3799⟩,⟨⟨Z740,Z6042,Z740,Z740⟩,⟨(R Z1971 u118 118),(R Z6991 u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3042,(R (R Z7704 u89 89) u99 99),Z3042,Z3042⟩,Z4427⟩,⟨⟨(R u85 Z1129 85),Z6374,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2214 u11 11),(R Z7130 u71 71),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3317,Z5123⟩,⟨⟨Z1485,Z6642,Z1485,Z1485⟩,⟨(R u48 Z2406 48),(R (R Z7262 u74 74) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3555,Z5389⟩⟩,⟨⟨⟨Z471,Z5824,Z471,Z471⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6862 u68 68),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7530,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6120 u71 71) u83 83),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2044 48),Z7016,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3081,(R Z7735 u99 99),Z3081,Z3081⟩,Z4731⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z6432 u54 54) u83 83) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2274 112),(R Z7152 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3339,Z5189⟩,⟨⟨(R u32 Z1534 32),Z6710,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7285 u54 54) u74 74) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3633,Z5543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5610,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1601 96),(R (R (R (R Z6759 u54 54) u68 68) u74 74) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2550 113),(R Z7434 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3697⟩,⟨⟨Z628,Z5871,Z628,Z628⟩,⟨(R Z1870 u68 68),(R Z6907 u74 74),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2978,(R (R Z7588 u83 83) u99 99),Z2978,Z2978⟩,Z3886⟩,⟨⟨Z990,(R Z6178 u74 74),Z990,Z990⟩,⟨(R Z2130 u97 97),(R (R Z7073 u71 71) u99 99),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3157 u117 117),(R Z7781 u99 99),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4910⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z6550 u54 54) u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2338,(R Z7208 u74 74),Z2338,Z2338⟩,Z3437,Z5267⟩⟩,⟨⟨⟨Z289,Z5699,Z289,Z289⟩,⟨(R u96 Z1649 96),(R Z6798 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2660,(R Z7460 u99 99),Z2660,Z2660⟩,Z3760⟩,⟨⟨Z688,(R (R Z5987 u68 68) u89 89),Z688,Z688⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6961 u83 83),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z3009,(R Z7690 u89 89),Z3009,Z3009⟩,Z4183⟩,⟨⟨(R u85 Z1070 85),(R Z6300 u83 83),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2170,(R (R Z7099 u71 71) u83 83),Z2170,Z2170⟩,⟨Z3260,Z7817,Z3260,Z3260⟩,Z5068⟩,⟨⟨(R u32 Z1431 32),(R Z6598 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2364 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501,Z5342⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5746,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1734 u2 2),(R (R Z6836 u68 68) u89 89),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 Z2698 49),(R Z7491 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3823⟩,⟨⟨(R u75 Z762 75),(R Z6066 u99 99),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1978,Z6995,Z1978,Z1978⟩,⟨Z3046,(R Z7710 u89 89),Z3046,Z3046⟩,Z4503⟩,⟨⟨(R u55 Z1167 55),(R (R Z6406 u83 83) u89 89),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2236 u99 99),(R Z7135 u71 71),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3321,Z5144⟩,⟨⟨(R u85 Z1506 85),(R (R Z6656 u54 54) u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2428 112),(R Z7266 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566,Z5405⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5830,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6867 u68 68),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2866 u54 54),Z7540,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3863⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z6134 u71 71) u99 99),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u48 Z2050 48),(R (R Z7028 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,Z7745,Z3105,Z3105⟩,Z4773⟩,⟨⟨Z1255,(R (R Z6500 u89 89) u99 99),Z1255,Z1255⟩,⟨(R u112 Z2286 112),(R Z7161 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3375,Z5217⟩,⟨⟨(R u96 Z1548 96),(R (R (R Z6726 u54 54) u68 68) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2476 112),(R Z7398 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3642,Z5561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5652,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1606 96),(R Z6779 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2557 113),(R (R (R Z7439 u54 54) u89 89) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3704⟩,⟨⟨(R Z643 u9 9),(R Z5956 u68 68),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1880,(R Z6915 u74 74),Z1880,Z1880⟩,⟨Z2989,(R Z7596 u83 83),Z2989,Z2989⟩,Z4115⟩,⟨⟨Z996,(R (R Z6192 u74 74) u89 89),Z996,Z996⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7079 u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3182 u54 54),(R (R (R Z7789 u54 54) u99 99) u118 118),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4939⟩,⟨⟨Z1362,(R Z6570 u99 99),Z1362,Z1362⟩,⟨Z2342,(R (R Z7220 u74 74) u83 83),Z2342,Z2342⟩,Z3452,Z5289⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5704,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1653 96),(R Z6803 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2671,(R (R Z7469 u54 54) u118 118),Z2671,Z2671⟩,Z3764⟩,⟨⟨(R Z718 u74 74),(R Z5998 u68 68),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1931,(R Z6969 u83 83),Z1931,Z1931⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7695 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4275⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6326,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2185 u74 74),(R (R (R Z7119 u71 71) u89 89) u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7825 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5072⟩,⟨⟨(R u96 Z1450 96),(R (R Z6612 u54 54) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7252 u54 54) u74 74) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3508,Z5360⟩⟩,⟨⟨⟨Z356,Z5775,Z356,Z356⟩,⟨Z1749,(R (R (R Z6843 u54 54) u68 68) u118 118),Z1749,Z1749⟩,⟨(R u55 Z2795 55),(R (R (R Z7496 u54 54) u83 83) u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3828⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6078,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u55 Z1994 55),Z7000,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z3050,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3050,Z3050⟩,Z4543⟩,⟨⟨(R u32 Z1216 32),(R (R Z6416 u83 83) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2249 48),(R (R Z7142 u71 71) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3325,Z5150⟩,⟨⟨(R u32 Z1520 32),(R (R Z6678 u54 54) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2433 112),(R Z7272 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613,Z5459⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),Z5834,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1822,(R (R (R Z6876 u54 54) u68 68) u118 118),Z1822,Z1822⟩,⟨(R u113 Z2924 113),Z7546,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3869⟩,⟨⟨Z922,(R Z6139 u71 71),Z922,Z922⟩,⟨(R u112 Z2067 112),Z7035,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3114,(R (R Z7749 u54 54) u118 118),Z3114,Z3114⟩,Z4814⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6510 u89 89),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2308,(R Z7170 u71 71),Z2308,Z2308⟩,Z3394,Z5227⟩,⟨⟨(R u96 Z1558 96),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2481 112),Z7403,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649,Z5565⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21204 ok21204)
