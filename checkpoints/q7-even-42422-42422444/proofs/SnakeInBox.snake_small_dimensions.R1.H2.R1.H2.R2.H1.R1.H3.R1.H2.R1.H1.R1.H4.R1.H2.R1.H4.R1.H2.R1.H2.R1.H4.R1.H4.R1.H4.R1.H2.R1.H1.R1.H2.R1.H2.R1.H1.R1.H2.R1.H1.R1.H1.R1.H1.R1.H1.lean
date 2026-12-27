import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 1157559260491448428) (lf 57349)) (node (lf 57727112241189) (lf 1144009973803499566) (lf 115458787917846) (lf 57727112241189)) (node (lf 50033081294923) (lf 8855148809891132719132) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443613413) (lf 1135026964945403994) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217674757) (lf 3539297) (lf 882780300735184904) (lf 42334217674757)) (node (lf 16174686381) (lf 981896879892283468) (lf 111061815083046) (lf 16174686381)) (node (lf 13893165199) (lf 8043555122140730982430) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 1144030862041071700) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252833928) (lf 89619862044688) (lf 945832894541742092) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 6420178585559972954128) (lf 1062957271447273508) (lf 137451705696443)) (node (lf 9003002018649834406084) (lf 8043618178033072422952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243499579) (lf 1157562552718147598) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7969714099905612644488) (lf 878297595452440606) (lf 675621311321653268) (lf 7969714099905612644488)) (node (lf 1515681) (lf 711652309779857432) (lf 9224434994127162933316) (lf 1515681)) (node (lf 6241820701) (lf 9372026947921477763116) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 91270269943844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 639585920856735752) (lf 2483200005)) (node (lf 163831125229612) (lf 131953476264048) (lf 7748380190965030502422) (lf 163831125229612)) (node (lf 59928551710789) (lf 7527046286976412385308) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 900822185827434554) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453707914) (lf 3252619) (lf 8707529812508821061644) (lf 918828892453707914)) (node (lf 1499191) (lf 1135023665269669972) (lf 108864805060676) (lf 1499191)) (node (lf 16174948559) (lf 954862087652933662) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 9372081028500401651824) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283283) (lf 783715955561054232) (lf 7305586271203111387150) (lf 117110136283283)) (node (lf 12685058205) (lf 810742500590714896) (lf 1126034055449444388) (lf 12685058205)) (node (lf 103367511432038939215151174) (lf 1080956277062549544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727732084845) (lf 10805755926) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990895282853224596) (lf 1080953531370700830) (lf 129752305074196) (lf 990895282853224596)) (node (lf 1459212463588810756) (lf 900818891721736216) (lf 1098989367538286666) (lf 1459212463588810756)) (node (lf 6376087639) (lf 9150422825756193669166) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 141298385092646) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3342667) (lf 91268592222216) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 1135007172595253302) (lf 9076680872263355498518) (lf 1062952877965025420)) (node (lf 121509793849485) (lf 6863008536317934354460) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 9298239979323086733370) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 3416479) (lf 137448349712396) (lf 113810124972175)) (node (lf 135801968320663) (lf 1117024659922944112) (lf 13556842570) (lf 135801968320663)) (node (lf 1089990970819895490) (lf 8043618172535514284062) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 8523800663) (lf 141296371826696) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650327047) (lf 1080953530968047640) (lf 78068681310222) (lf 30238650327047)) (node (lf 8523341855) (lf 7527109330774125920272) (lf 1098969576328986662) (lf 8523341855)) (node (lf 16711885013) (lf 1080962878159061036) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131228) (lf 2105380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843072142) (lf 1080956280485314600) (lf 9076545763175022510100) (lf 8191210140627843072142)) (node (lf 5839052807) (lf 7600959361861928157208) (lf 5839052807) (lf 5839052807)) (node (lf 778333) (lf 1144014372990861366) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 1098986069003108385) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033271307) (lf 3424597) (lf 1107960283042971656) (lf 5033271307)) (node (lf 3288719405) (lf 918844288233209928) (lf 1125982378402840598) (lf 3288719405)) (node (lf 12322848423588720623630) (lf 8043735265026314502172) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17047339182) (lf 9372026963314640552008) (lf 17047339182) (lf 17047339182))) (node (node (lf 26939175837705) (lf 734173610343907344) (lf 1098955282677383180) (lf 26939175837705)) (node (lf 12416639129) (lf 7600743184681767469072) (lf 137454792163436) (lf 12416639129)) (node (lf 102762974726248130400518164) (lf 9298275992726942973982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 88520082128908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 900827138327379996) (lf 7748524301755060109326) (lf 13745439023113)) (node (lf 466993) (lf 6346382606463792283672) (lf 134148204068914) (lf 466993)) (node (lf 138003676356819) (lf 918828887755554860) (lf 138003676356819) (lf 138003676356819)) (node (lf 17114783967) (lf 13557047370) (lf 17114783967) (lf 17114783967))) (node (node (lf 1368103) (lf 1116987276527599660) (lf 9076689878363098628116) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9298140881439586730008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810641) (lf 112162266333260) (lf 1810641) (lf 1810641)) (node (lf 3309861) (lf 141300801011786) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 1157562559697469558) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 107214867431482) (lf 135249997512726) (lf 89464347826477860678582308)) (node (lf 1486237360156401674) (lf 810740302372732956) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 974953) (lf 7379535399074901999670) (lf 974953) (lf 974953))) (node (node (lf 95117487743115) (lf 3285391) (lf 945830695518486536) (lf 95117487743115)) (node (lf 168229171806259) (lf 1135019267223158860) (lf 134151559610406) (lf 168229171806259)) (node (lf 5436465229) (lf 7527055295275178770462) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 9372081013107238862932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 115458788458643) (lf 1080953530431176720) (lf 9003074034455920082956) (lf 115458788458643)) (node (lf 1548349) (lf 7526983229984559317008) (lf 108858631045156) (lf 1548349)) (node (lf 9003002017000365523092) (lf 900812290222784552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204713140443) (lf 141297176576020) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1286173) (lf 837759151492251678) (lf 675621314945531924) (lf 1286173)) (node (lf 2105505) (lf 7527028270378879615000) (lf 9076707920249398837318) (lf 2105505)) (node (lf 14832853205) (lf 837768498414829614) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 111061479538724) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 7748299118475156291592) (lf 1543577607)) (node (lf 1417261) (lf 139650057658494) (lf 891795194289471510) (lf 1417261)) (node (lf 44535388872717) (lf 9371720694350722990108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 9371864826031473524794) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 3449251) (lf 675616916899020812) (lf 17043571204103)) (node (lf 65425170161715) (lf 119859854393430) (lf 129755526299716) (lf 65425170161715)) (node (lf 14027432081) (lf 1144013272002838558) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 141303082745889) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136348821) (lf 819744752580083736) (lf 91268994875406) (lf 117110136348821)) (node (lf 16980091037) (lf 774698306516647952) (lf 1062940778772709414) (lf 16980091037)) (node (lf 1777753) (lf 9298239969427482083368) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 141297310908438) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882882575) (lf 1144003926154002462) (lf 747678904554389524) (lf 52228882882575)) (node (lf 125908377215173) (lf 981883685014552600) (lf 9003074072938827055186) (lf 125908377215173)) (node (lf 6376054863) (lf 7822320302841473335342) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 141300800766002) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 111059801817096) (lf 92919001391241)) (node (lf 3288719375) (lf 918836589504331834) (lf 9002902903167637831702) (lf 3288719375)) (node (lf 121509793800333) (lf 8043618171436002656284) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366828) (lf 9372080998813587701818) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 113811198697611) (lf 3539325) (lf 891789696731217932) (lf 113811198697611)) (node (lf 1107986675685179542) (lf 1135043456478969976) (lf 137452510462026) (lf 1107986675685179542)) (node (lf 1089990970752647314) (lf 7600959365160463040542) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140204444672243) (lf 9395511308) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10256632915856673923078) (lf 1144003925751349272) (lf 1062927584633061390) (lf 10256632915856673923078)) (node (lf 17114325179) (lf 9297996761853464100880) (lf 909834881834975282) (lf 17114325179)) (node (lf 16711884953) (lf 7822239236948668891180) (lf 16711884953) (lf 16711884953)) (node (lf 9445872510601273245884) (lf 1318962) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270361) (lf 783720904101576748) (lf 1062930883168059412) (lf 270361)) (node (lf 13826056386) (lf 9298059816646293913624) (lf 13826056386) (lf 13826056386)) (node (lf 761937) (lf 954865387664212026) (lf 761937) (lf 761937)) (node (lf 3490077) (lf 909835981346619425) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597722763) (lf 3539287) (lf 7305658325498614562824) (lf 9597722763)) (node (lf 3288703017) (lf 954873085252239432) (lf 13153894436) (lf 3288703017)) (node (lf 114912858300559) (lf 1080949679992782876) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188991536) (lf 9371900864724097204300) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 82209907429036952849072136) (lf 783715955024183312) (lf 882782499758440460) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 5829873768000938803216) (lf 91262820859940) (lf 16711622837)) (node (lf 121510330785989) (lf 774711500656181288) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 1157559254048997388) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054144109948558278664) (lf 954852741669879836) (lf 9076689875064563744782) (lf 84628054144109948558278664)) (node (lf 1056817) (lf 7379400274593406222360) (lf 891820485338775620) (lf 1056817)) (node (lf 999920078253867210) (lf 8043708252224643252268) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056895) (lf 17248698450) (lf 1056895) (lf 1056895))) (node (node (lf 3691372583) (lf 819750800632234030) (lf 8707809040083765051412) (lf 3691372583)) (node (lf 110514274869385) (lf 9372080980121890029592) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 954876382780489806) (lf 2105561) (lf 2105561)) (node (lf 3522857) (lf 115455700910113) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 106663500726410) (lf 3350935) (lf 7453115184498247565320) (lf 106663500726410)) (node (lf 101716168335497) (lf 112163273736268) (lf 882787994900398102) (lf 101716168335497)) (node (lf 120410416439435) (lf 7822176177757792567324) (lf 120410416439435) (lf 120410416439435)) (node (lf 974887) (lf 9371846809433940754486) (lf 974887) (lf 974887))) (node (node (lf 112711552835723) (lf 3457393) (lf 78074720927756) (lf 112711552835723)) (node (lf 134702591025301) (lf 1080977171206242382) (lf 13288128562) (lf 134702591025301)) (node (lf 5436448841) (lf 8855220868584682405918) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028083) (lf 1144046255204073558) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243008891927830532) (lf 1144021517400522768) (lf 81373390077966) (lf 1243008891927830532)) (node (lf 4094009373) (lf 8043492064049366286352) (lf 115455700910116) (lf 4094009373)) (node (lf 52232641470535) (lf 7822338313941447966760) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067032763) (lf 891794098737430548) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958028) (lf 918823944785068062) (lf 9932406804) (lf 10478164998020239958028)) (node (lf 1663171) (lf 7527046284777389129752) (lf 1062958370959196230) (lf 1663171)) (node (lf 14832804045) (lf 98967724146734) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 141303753916452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 6124994647185017716744) (lf 2617368583)) (node (lf 7315234853) (lf 918834390481076278) (lf 1062931982679687190) (lf 7315234853)) (node (lf 100344827939109294114897932) (lf 837768497206870044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 981886979388653626) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 3187075) (lf 107761535320076) (lf 43433863553039)) (node (lf 65425170161703) (lf 138551552344150) (lf 111063962566726) (lf 65425170161703)) (node (lf 8855378520966094717072) (lf 8855256897381701435422) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298262528114529304756) (lf 725160912994074632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519248530) (lf 918823944382414872) (lf 111060204470286) (lf 954862087519248530)) (node (lf 4228341807) (lf 7379481334988652527632) (lf 7748524314949199642662) (lf 4228341807)) (node (lf 5973401625) (lf 819754099771097132) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 945838390623084566) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551960982613844549646) (lf 819747502097350696) (lf 81370840072212) (lf 10551960982613844549646)) (node (lf 1026932878649893058) (lf 7600878297068635340824) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6375989279) (lf 9372080992216517935150) (lf 6375989279) (lf 6375989279)) (node (lf 3211543) (lf 141304022384690) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92369178460297) (lf 3539279) (lf 134149546344456) (lf 92369178460297)) (node (lf 11879702695) (lf 102265520832570) (lf 9076707893861119770646) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 8855337961075482624028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734799) (lf 954873077937373256) (lf 17114734799) (lf 17114734799))) (node (node (lf 927837190414786698) (lf 3441023) (lf 1125976880844144652) (lf 927837190414786698)) (node (lf 3825655849) (lf 5756068777307456864272) (lf 135254024044626) (lf 3825655849)) (node (lf 64327135158341) (lf 8855364983772758523934) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654621749490) (lf 141296639705100) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 100615985504407) (lf 774708756574732316) (lf 7453232281387094294542) (lf 100615985504407)) (node (lf 12819226783) (lf 900799096083251216) (lf 108858631045170) (lf 12819226783)) (node (lf 67626072694859) (lf 7527109346167288709164) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 13154394180) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319065) (lf 837764099630121004) (lf 882786897804951572) (lf 1319065)) (node (lf 57729259987013) (lf 8855364980474223640600) (lf 57729259987013) (lf 57729259987013)) (node (lf 663585) (lf 1135009372759359546) (lf 663585) (lf 663585)) (node (lf 3440927) (lf 1157540566243360838) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155085) (lf 3539291) (lf 8707610875103090622472) (lf 1155085)) (node (lf 7583703081) (lf 1080973874818842696) (lf 852004) (lf 7583703081)) (node (lf 122609439695047) (lf 9372062967922403770396) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177937) (lf 9372062994310682837068) (lf 16175177937) (lf 16175177937))) (node (node (lf 97316511015049) (lf 837759150552727568) (lf 891789699013197836) (lf 97316511015049)) (node (lf 1531963) (lf 6862891436130552741904) (lf 108856349179940) (lf 1531963)) (node (lf 117112149942421) (lf 918833291304992808) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 17248141326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84122774184073) (lf 1080953531236483100) (lf 8707773007988211138574) (lf 84122774184073)) (node (lf 1564849) (lf 702645110525100056) (lf 909834883848290372) (lf 1564849)) (node (lf 1126021967331868874) (lf 1080958476085805100) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105599) (lf 15839010924) (lf 2105599) (lf 2105599))) (node (node (lf 819750800968704162) (lf 918841538044854318) (lf 9003074038853966594068) (lf 819750800968704162)) (node (lf 119310502109321) (lf 810734804814512156) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 116560312844372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260715) (lf 1062964971585765458) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 4630585349) (lf 3473729) (lf 9076428662987640897544) (lf 4630585349)) (node (lf 101166412513416) (lf 12080930902) (lf 1098960780235407382) (lf 101166412513416)) (node (lf 981896882577490058) (lf 810742501396021276) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584161833) (lf 1144014369366655030) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552966797) (lf 3178869) (lf 6124985642184786214924) (lf 112711552966797)) (node (lf 1098981675520925844) (lf 116559171993684) (lf 15838576690) (lf 1098981675520925844)) (node (lf 5436416017) (lf 837768497341087774) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028069) (lf 9298276025712291807322) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516071190675) (lf 878288798956634136) (lf 666610817155891214) (lf 99516071190675)) (node (lf 12685107373) (lf 7379454313390888255504) (lf 135247849914404) (lf 12685107373)) (node (lf 65426781003799) (lf 9298086847040151207976) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663316666) (lf 81370840047636) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121508719730837) (lf 954870333990141982) (lf 108861583835156) (lf 121508719730837)) (node (lf 42336097181701) (lf 6862972505321892069400) (lf 9224434995226674561094) (lf 42336097181701)) (node (lf 14832738461) (lf 7822239238048180518958) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 909818394999078950) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 7748308125674411048968) (lf 4765048839)) (node (lf 130304812884109) (lf 100066497577014) (lf 7305793441184017317910) (lf 130304812884109)) (node (lf 121509793849541) (lf 98966516187164) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823949) (lf 9150566947541339553850) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365067) (lf 3309947) (lf 9396092940) (lf 87420906365067)) (node (lf 135802102669479) (lf 1135026963804553306) (lf 134153707094086) (lf 135802102669479)) (node (lf 185823505580115) (lf 7527109338470707314718) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 891801246032773128) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650343447) (lf 954852741401444376) (lf 134149948997646) (lf 30238650343447)) (node (lf 4228309023) (lf 954862086713409552) (lf 8707773021182350671910) (lf 4228309023)) (node (lf 8120901705) (lf 927840490828185644) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180221) (lf 1157559254720086038) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 855771900802154638) (lf 927833893154439208) (lf 7453232284685629177876) (lf 855771900802154638)) (node (lf 47834058006599) (lf 9297978751853001097240) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 927841590876684342) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 945863679390810145) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294652559497) (lf 3277139) (lf 882780298319003656) (lf 900812294652559497)) (node (lf 11745419407) (lf 1116994973108994106) (lf 9076743922658138800150) (lf 11745419407)) (node (lf 8707854109071898083468) (lf 9298077833243826683932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617742) (lf 1135017065582346312) (lf 17047617742) (lf 17047617742))) (node (node (lf 9346855575561) (lf 734170311808974864) (lf 9076545758776975998988) (lf 9346855575561)) (node (lf 8120639529) (lf 810731505474273296) (lf 16509747304) (lf 8120639529)) (node (lf 102762974726248130400632900) (lf 9298140884738121613342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139654554599606) (lf 1157533965281181708) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 100065759912082) (lf 819744752848519196) (lf 78072305303566) (lf 100065759912082)) (node (lf 516129) (lf 9298239956233342550032) (lf 1062960569982206002) (lf 516129)) (node (lf 121510733439179) (lf 9371783753541599313964) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889951) (lf 13288611910) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 160531650773029) (lf 954857689941966892) (lf 7453376399873705295892) (lf 160531650773029)) (node (lf 57729796874309) (lf 8043735262827291246616) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827025) (lf 981894682009878600) (lf 1827025) (lf 1827025)) (node (lf 3178789) (lf 1157560357452955718) (lf 3178789) (lf 3178789)))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 74773770420232) (lf 24740957921293)) (node (lf 11879702673) (lf 1144024267454660680) (lf 16778215460) (lf 11879702673)) (node (lf 122609439694991) (lf 6862963501421172195358) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 9372026966613175435342) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 918823943845543952) (lf 909804097522712588) (lf 114908697043081)) (node (lf 8254873651) (lf 702640712478588944) (lf 891820483057057828) (lf 8254873651)) (node (lf 134705007206597) (lf 1144013272673927208) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 1157533965415399438) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007063) (lf 756694358199435294) (lf 1107963581578412046) (lf 119309428007063)) (node (lf 1548465) (lf 810734804546076696) (lf 945863680867319876) (lf 1548465)) (node (lf 8389369947) (lf 9298140892434703007788) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 16510099574) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 981891932828155950) (lf 10066739222) (lf 1384489)) (node (lf 972888033719779464) (lf 7600770212876601507868) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990851) (lf 119858847760470) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 141303082745960) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 1157560360003092588) (lf 90117)) (node (lf 57727112241161) (lf 100067639058486) (lf 10067181590) (lf 57727112241161)) (node (lf 50032947060747) (lf 9150296715071022415900) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906676933) (lf 1144034164200161370) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3178861) (lf 7748524298456525225992) (lf 42334217805837)) (node (lf 11879653521) (lf 981896882039767116) (lf 115459861659686) (lf 11879653521)) (node (lf 14966972559) (lf 810743601041883166) (lf 14966972559) (lf 14966972559)) (node (lf 16846315731) (lf 9298140914424935563348) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 107212048089104) (lf 8707809035685718540300) (lf 10134659219)) (node (lf 137451705696443) (lf 810734804009205776) (lf 1098986069003108388) (lf 137451705696443)) (node (lf 8117540287063797563540) (lf 9297996775047603634216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1702428837122097210) (lf 10805739540) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7969822190145161576596) (lf 98966986539038) (lf 7231799298206673846292) (lf 7969822190145161576596)) (node (lf 2105529) (lf 8855148807692109463576) (lf 909835983359918150) (lf 2105529)) (node (lf 8389369933) (lf 9298276000423524368428) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 107756703219745) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 81372987424776) (lf 4630683653)) (node (lf 163830319906826) (lf 136351522775160) (lf 747680008495218710) (lf 163830319906826)) (node (lf 42336231399437) (lf 7822194192156302082076) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 8043681238323460374586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828892453732493) (lf 3375481) (lf 9076464693983683182604) (lf 918828892453732493)) (node (lf 31339772796967) (lf 1135023667417153620) (lf 111063828348996) (lf 31339772796967)) (node (lf 14027448465) (lf 98966650404894) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 9372081032898448162936) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339658901) (lf 878297595049787416) (lf 675618016410648590) (lf 99516339658901)) (node (lf 16980091061) (lf 6862963493724590800912) (lf 891803990382493734) (lf 16980091061)) (node (lf 103366625961301253300994070) (lf 1134999473396301864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732084829) (lf 141297310793750) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990895282853224588) (lf 1080971123556745246) (lf 134150351650836) (lf 990895282853224588)) (node (lf 1459212463857246212) (lf 918833290231250968) (lf 9003074068540780544074) (lf 1459212463857246212)) (node (lf 6376087631) (lf 9297996778346138517550) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 1157554857747251238) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 9127215112) (lf 40134926016521)) (node (lf 129754989961356) (lf 1144014371850010678) (lf 7748524306153106620438) (lf 129754989961356)) (node (lf 130305886871693) (lf 7527091322972686172188) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 9372026955618059157562) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113811198713999) (lf 3441021) (lf 747674506507878412) (lf 113811198713999)) (node (lf 855785096552431766) (lf 1135039058432458864) (lf 129755928952906) (lf 855785096552431766)) (node (lf 981901281160872082) (lf 8855274911780210950174) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800631) (lf 1157559253780561928) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836371463) (lf 1116982327987077144) (lf 891790796242845710) (lf 47830836371463)) (node (lf 12819325111) (lf 7822257235954015617040) (lf 1107976775717945382) (lf 12819325111)) (node (lf 14564368537) (lf 1116991675178090540) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131196) (lf 11140382753) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 1116985077504344104) (lf 882786895388885012) (lf 1318945)) (node (lf 12027664488512367419398) (lf 7822320290746845429784) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778321) (lf 900822192135667770) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 1107993268392067105) (lf 3391773) (lf 3391773)))) (node (node (node (lf 122891) (lf 3359063) (lf 1125974681820889096) (lf 122891)) (node (lf 3288719401) (lf 927851485340483656) (lf 9076897045045469675542) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 8855392004271011168284) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 9372081006510169096264) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 878288798419763216) (lf 1107962482066341900) (lf 44531361882121)) (node (lf 16711622839) (lf 7822104113566684741648) (lf 135256305746036) (lf 16711622839)) (node (lf 119311307530437) (lf 9372080983420424912926) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 141296640262156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301653) (lf 918823944650850332) (lf 891790798524825614) (lf 31337759301653)) (node (lf 466977) (lf 6420169582758764707864) (lf 135247849914418) (lf 466977)) (node (lf 138003676356811) (lf 8043699245025388494892) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114783935) (lf 17248632906) (lf 17114783935) (lf 17114783935))) (node (node (lf 30239724216359) (lf 1135001675037114412) (lf 909808495569223700) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 9371927857734559154200) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105565) (lf 981896881033134156) (lf 2105565) (lf 2105565)) (node (lf 3326245) (lf 1062960569982205985) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 76974940848136) (lf 1597579)) (node (lf 89464347826477860678582280) (lf 109963243708488) (lf 137449020801046) (lf 89464347826477860678582280)) (node (lf 1486237360290619402) (lf 7379454319987958022172) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 860231) (lf 7822257256844736544822) (lf 860231) (lf 860231))) (node (node (lf 112709673787531) (lf 3375473) (lf 9076743914961557405704) (lf 112709673787531)) (node (lf 20535754803) (lf 1135019269370642508) (lf 135251071254566) (lf 20535754803)) (node (lf 5436465225) (lf 7600842271570151194654) (lf 5436465225) (lf 5436465225)) (node (lf 204517485248629) (lf 1135026961187029078) (lf 204517485248629) (lf 204517485248629))) (node (node (lf 1220629) (lf 1116982327450206224) (lf 9076861010750892507148) (lf 1220629)) (node (lf 4094124077) (lf 7600770206279531741200) (lf 1062958370958917668) (lf 4094124077)) (node (lf 9003002018649834291348) (lf 8855337967672552390696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204713140411) (lf 747678904554364948) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478020867438799912972) (lf 878304192522305566) (lf 8707538824106122330132) (lf 10478020867438799912972)) (node (lf 9445588753034933305504) (lf 756688306053644312) (lf 945864780378947654) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 900818893198131246) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 10805379108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 666607518621007880) (lf 2617319431)) (node (lf 3288703013) (lf 139651064430718) (lf 909809593067388950) (lf 3288703013)) (node (lf 59928551661581) (lf 810743600907665436) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 8043708259921224646714) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43431850270727) (lf 3473785) (lf 9076473701182937939980) (lf 43431850270727)) (node (lf 30239992635415) (lf 131952334995542) (lf 134153572876356) (lf 30239992635415)) (node (lf 16174948553) (lf 6863008537417445982238) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 725156514947497992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 810733705035423890) (lf 837759151089598488) (lf 9529868302) (lf 810733705035423890)) (node (lf 9298010295745849426076) (lf 8043555114444149587984) (lf 7748515307749944885286) (lf 9298010295745849426076)) (node (lf 5973401685) (lf 9372026945722454507560) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 882787994900373526) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431767) (lf 774711505823563816) (lf 882786895388770324) (lf 52231030431767)) (node (lf 125908377247941) (lf 1135006072345427992) (lf 9224471044914414518380) (lf 125908377247941)) (node (lf 8523604055) (lf 8855337970971087274030) (lf 8523604055) (lf 8523604055)) (node (lf 3178773) (lf 115459526115378) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187435657) (lf 3359055) (lf 115457848393736) (lf 110511187435657)) (node (lf 4228243495) (lf 918841538850160698) (lf 9076689879462610255894) (lf 4228243495)) (node (lf 130305886822541) (lf 7600959364060951412764) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 9371864833728054919240) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113811198828687) (lf 3359103) (lf 909804095509135372) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 1144050655733727352) (lf 14093713490) (lf 9076653869361651826838)) (node (lf 1744981) (lf 7822320294045380313118) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 10805673996) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777044238889312262) (lf 734173611149213724) (lf 1098956382188896270) (lf 10256777044238889312262)) (node (lf 12819292335) (lf 9371783738148436525072) (lf 107759119401010) (lf 12819292335)) (node (lf 1117012018828214424) (lf 8043600165833586163756) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 2089087) (lf 2105394) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 98967590559788) (lf 1125981278890770452) (lf 270353)) (node (lf 1646665) (lf 9371864807339775852568) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 102266661683258) (lf 761889) (lf 761889)) (node (lf 3522845) (lf 909835987185123398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 7453232278088559411208) (lf 13624254603)) (node (lf 3288702993) (lf 109962102227016) (lf 13288128548) (lf 3288702993)) (node (lf 14027448519) (lf 9371927859933582409756) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132188794928) (lf 9298140910026889052236) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849055752) (lf 98966986424336) (lf 8707745985290935238668) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 6198808649475800924176) (lf 882796790993436708) (lf 12416524441)) (node (lf 134705007206611) (lf 7822203205952626606120) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775325369) (lf 725160913396727822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210772) (lf 954870333855924252) (lf 9224263827654508593166) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 7526974227183351070744) (lf 9002902928456405270596) (lf 96718788214909369626001440)) (node (lf 1126021967399051474) (lf 8043735273822407524396) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056893) (lf 1319016) (lf 1056893) (lf 1056893))) (node (node (lf 3154436103) (lf 837765199141748782) (lf 1062930883168501780) (lf 3154436103)) (node (lf 114912455614601) (lf 6198817663272125448220) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 113261777961038) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 115459526295634) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 7748263089678137262088) (lf 872488965)) (node (lf 828759099802173576) (lf 113261778591822) (lf 891795194289356822) (lf 828759099802173576)) (node (lf 981897982156300482) (lf 756690505076899868) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 581671) (lf 9371864823832450269238) (lf 581671) (lf 581671))) (node (node (lf 95118293082253) (lf 3482023) (lf 639588115316588556) (lf 95118293082253)) (node (lf 134702859460757) (lf 1117005968225271886) (lf 13556596786) (lf 134702859460757)) (node (lf 7583965261) (lf 9150368773764572102686) (lf 7583965261) (lf 7583965261)) (node (lf 136905641320661) (lf 1144052852273938518) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1243039678253408260) (lf 734172511369134104) (lf 666610812592488462) (lf 1243039678253408260)) (node (lf 8389107757) (lf 8855148803294062952464) (lf 1062964968028782628) (lf 8389107757)) (node (lf 65427317907539) (lf 918826688732299304) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204578660539) (lf 945837291111456788) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736230924) (lf 918841536971112478) (lf 91269397528596) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 7822194189957278826520) (lf 1098987168515031110) (lf 1728707)) (node (lf 16980353237) (lf 981883686490947630) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 137449758998564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 675614714251886600) (lf 4764852231)) (node (lf 7315234829) (lf 927841589735833654) (lf 1098960780235522070) (lf 7315234829)) (node (lf 114912724082885) (lf 900818891990171676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 1135009369000951866) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43433863667727) (lf 3219847) (lf 108861046964236) (lf 43433863667727)) (node (lf 65424633159703) (lf 139648916504662) (lf 115462009143366) (lf 65424633159703)) (node (lf 1728595) (lf 9297978755151535980574) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 10805641224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519273109) (lf 918841536568459288) (lf 115458251046926) (lf 954862087519273109)) (node (lf 4228341791) (lf 7822203192758487072784) (lf 891803992664358950) (lf 4228341791)) (node (lf 5973385289) (lf 837768498280611884) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 88520753217558) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550765582) (lf 837761900606865448) (lf 1098959680723779604) (lf 86441664369572614550765582)) (node (lf 1026937276696404162) (lf 7822239225953552613400) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523603999) (lf 837769598329110582) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 891820483057057825) (lf 3277079) (lf 3277079)))) (node (node (node (lf 109961364504713) (lf 3162451) (lf 135249057988616) (lf 109961364504713)) (node (lf 11879702671) (lf 981886984287633466) (lf 945838392099880982) (lf 11879702671)) (node (lf 8707800064226900869260) (lf 9298059818845317169180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734767) (lf 8855392028460266979400) (lf 17114734767) (lf 17114734767))) (node (node (lf 927837191354318991) (lf 3473791) (lf 7231871351402665394188) (lf 927837191354318991)) (node (lf 3825655833) (lf 5829855753602429288464) (lf 137453047332946) (lf 3825655833)) (node (lf 46734814781461) (lf 9150512888952648220702) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822262) (lf 882782497342234636) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 747675610448707598) (lf 100615985488019)) (node (lf 17114325167) (lf 8855337954478412857360) (lf 1062958370958917682) (lf 17114325167)) (node (lf 12765570287955625001034) (lf 8043618180232095678508) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 14093889002893577273406) (lf 17248583748) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319057) (lf 900814494413422636) (lf 8707745989688981749780) (lf 1319057)) (node (lf 40136939708425) (lf 9298086838244058185752) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 1144016572014116922) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473695) (lf 108862456528966) (lf 3473695) (lf 3473695)))) (node (node (node (lf 15944059559947) (lf 3318163) (lf 9076545756577952743432) (lf 15944059559947)) (node (lf 7583703057) (lf 1117002669690388552) (lf 15838576676) (lf 7583703057)) (node (lf 13893198023) (lf 9372080982320913285148) (lf 13893198023) (lf 13893198023)) (node (lf 16175177905) (lf 9372081008709192351820) (lf 16175177905) (lf 16175177905))) (node (node (lf 114908697059465) (lf 878304191582781456) (lf 8707754992490189996044) (lf 114908697059465)) (node (lf 8254890043) (lf 7379400270195359711248) (lf 6979731492) (lf 8254890043)) (node (lf 134704470319253) (lf 954862088324022312) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812229816) (lf 88520215789582) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462613) (lf 1116982328255512604) (lf 9002920913168100835342) (lf 101715094462613)) (node (lf 1564833) (lf 8043483061248158040088) (lf 8707773037675025088580) (lf 1564833)) (node (lf 1810525) (lf 1135001672419557420) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 17248911468) (lf 2105597) (lf 2105597))) (node (node (lf 95668787273890) (lf 927837191689322542) (lf 9076861015148939018260) (lf 95668787273890)) (node (lf 972891882211819716) (lf 6862900449926877265948) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 981901279079645268) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 1157554860700041298) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1409392645) (lf 3506497) (lf 5534662808028219293704) (lf 1409392645)) (node (lf 828759099802173576) (lf 13087703126) (lf 1107967979624366102) (lf 828759099802173576)) (node (lf 981897982089117834) (lf 6715389547731715719196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032777) (lf 9372026953419035902006) (lf 8121032777) (lf 8121032777))) (node (node (lf 774704907479523466) (lf 3277173) (lf 7231790286609372577804) (lf 774704907479523466)) (node (lf 134152768102548) (lf 981901277938794580) (lf 16375513138) (lf 134152768102548)) (node (lf 7583965201) (lf 900818892124389406) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 9372063002007264231514) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108257235091) (lf 756694357796782104) (lf 82472901722126) (lf 117108257235091)) (node (lf 12685107357) (lf 7600815242275805528080) (lf 137447141605412) (lf 12685107357)) (node (lf 65427317907527) (lf 954855485751328808) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135045111048782010) (lf 81372518350868) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 121508719730829) (lf 89620801568798) (lf 111060607123476) (lf 121508719730829)) (node (lf 46734143692805) (lf 7822203197156533583896) (lf 8707809069770579001418) (lf 46734143692805)) (node (lf 16980353181) (lf 7600896323561772761134) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 1157536166049300518) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3244363) (lf 675614717875765256) (lf 1122313)) (node (lf 103365905588364) (lf 981884785264377910) (lf 7748515298953851863062) (lf 103365905588364)) (node (lf 130305886871749) (lf 981883685282988060) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 9298140900131284402234) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 3342715) (lf 129751768203276) (lf 96216999387275)) (node (lf 135802102669463) (lf 1135026965952036954) (lf 135253218738246) (lf 135802102669463)) (node (lf 185823505596499) (lf 7600896314765679738910) (lf 185823505596499) (lf 185823505596499)) (node (lf 8121147479) (lf 1157533965012746248) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 89620398915608) (lf 135249460641806) (lf 47830836387863)) (node (lf 8523341879) (lf 981883684477681680) (lf 945847188192903206) (lf 8523341879)) (node (lf 5973286937) (lf 954862088592457772) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527069) (lf 1157560354231730198) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999887088878010510) (lf 954855490918711336) (lf 7748380189865518874644) (lf 999887088878010510)) (node (lf 5302198343) (lf 9371765728147973521432) (lf 5302198343) (lf 5302198343)) (node (lf 17114587343) (lf 954863188640956470) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 945863682545041476) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1138699) (lf 3293523) (lf 891787497707962376) (lf 1138699)) (node (lf 12819226767) (lf 1135009371618508858) (lf 1062931982680129558) (lf 12819226767)) (node (lf 1695823) (lf 9371864809538799108124) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 9298140907827865796680) (lf 17047617710) (lf 17047617710))) (node (node (lf 26939175854093) (lf 878285499884830736) (lf 909804095509250060) (lf 26939175854093)) (node (lf 8120639513) (lf 6862873421732043227152) (lf 16778215528) (lf 8120639513)) (node (lf 102762089264516544363790356) (lf 9150666011339979096094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 945832893064945676) (lf 2039929) (lf 2039929))) (node (node (lf 100066162573463) (lf 837759151358033948) (lf 1098956382189010958) (lf 100066162573463)) (node (lf 499769) (lf 9372026932528314974224) (lf 1107996566926999602) (lf 499769)) (node (lf 138003542139091) (lf 7822320301741961707564) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889919) (lf 17248600134) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1315075283132653572) (lf 94568939438124) (lf 7748524305053594992660) (lf 1315075283132653572)) (node (lf 57729259970569) (lf 8855392002071987912728) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 1135017069340753992) (lf 2105567) (lf 2105567)) (node (lf 3195173) (lf 1157562556476244038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42333143965709) (lf 3473761) (lf 1107960283043086344) (lf 42333143965709)) (node (lf 16174686383) (lf 954875282128011340) (lf 11140481062) (lf 16174686383)) (node (lf 13893197967) (lf 7379472335485979164702) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 981901273039814740) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559497) (lf 918841536031588368) (lf 8707773006888699510796) (lf 114910844559497)) (node (lf 11585104751533025091634) (lf 8043483056850111528976) (lf 909834881834975268) (lf 11585104751533025091634)) (node (lf 121510330671253) (lf 7527091329569755938856) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827377979483) (lf 88520216346638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094446217) (lf 774708756708950046) (lf 1125977980356329486) (lf 101715094446217)) (node (lf 1548449) (lf 6862900447727854010392) (lf 9076743947946906239044) (lf 1548449)) (node (lf 6241869853) (lf 9371927868729675431980) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 17248993398) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 1080959579020197934) (lf 107762206408726) (lf 26940786663461)) (node (lf 972891882211819656) (lf 7822131141761518780444) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990819) (lf 131953475846230) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 135247849914401) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 141837671120900) (lf 3277107) (lf 1157562559026380908) (lf 141837671120900)) (node (lf 57727112224777) (lf 107214598996022) (lf 129752439291926) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 9297870667660967264284) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547845) (lf 1144046258828066928) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 891787499989942280) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 1080976071694614604) (lf 11140923430) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 6862972508620426952734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126035163149394130) (lf 9298239993616737894484) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14161191059) (lf 981874338628845584) (lf 1098955282677825548) (lf 14161191059)) (node (lf 16778756283) (lf 6862900443329807499280) (lf 909835981346619428) (lf 16778756283)) (node (lf 9003002018649834406036) (lf 9371783751342576058408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1702429936633724986) (lf 9933168660) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969822190145161576584) (lf 107214464598046) (lf 7305586274501646270484) (lf 7969822190145161576584)) (node (lf 1450145) (lf 9297870665461944008728) (lf 8707773038774536716358) (lf 1450145)) (node (lf 6241755165) (lf 9372062976718496792620) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 108862456250404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 666607514057605128) (lf 4630814725)) (node (lf 163831125213194) (lf 138550546030716) (lf 9076545764274534137878) (lf 163831125213194)) (node (lf 59928551710733) (lf 774704903586414620) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 8043699252721969889338) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3408249) (lf 82472767504396) (lf 1171471)) (node (lf 34638307680295) (lf 1144030866671910996) (lf 115461874925636) (lf 34638307680295)) (node (lf 14027432137) (lf 1080962877219536926) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 1319041) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525703317) (lf 98966986489880) (lf 9076473702282449567758) (lf 117108525703317)) (node (lf 12684992669) (lf 7527046280379342618640) (lf 909818389160411174) (lf 12684992669)) (node (lf 103367511432038939215151126) (lf 9298140890235679752232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084797) (lf 747680004065992726) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117414157133615890572) (lf 1116982328389730334) (lf 135249863294996) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 954862087250280472) (lf 1098993765584797778) (lf 117111747322053)) (node (lf 8523604059) (lf 9371783754641110941742) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 108862456250418) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3440973) (lf 107761266884616) (lf 40134926082057)) (node (lf 1062952877965025420) (lf 1144021519950659638) (lf 891795196571336726) (lf 1062952877965025420)) (node (lf 130306155323533) (lf 9371765730346996776988) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 9298276008120105762874) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 3473789) (lf 76969169682444) (lf 96217938911371)) (node (lf 1107989974287311014) (lf 1144046257687216240) (lf 134153975529546) (lf 1107989974287311014)) (node (lf 1089987672217763986) (lf 9297996769550045495326) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 69826975031351) (lf 639588115115261964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 1134996726496591896) (lf 909805195020763150) (lf 47832447049751)) (node (lf 12819325103) (lf 8043618164838932889616) (lf 9076897053841562697766) (lf 12819325103)) (node (lf 16711885001) (lf 1135006073687605292) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 11141390374) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270367) (lf 1134999476013858856) (lf 891794094777843732) (lf 270367)) (node (lf 113263121064130) (lf 900803494129762328) (lf 113263121064130) (lf 113263121064130)) (node (lf 778273) (lf 918836590645182522) (lf 778273) (lf 778273)) (node (lf 3440925) (lf 1107993271278157892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033287691) (lf 3424599) (lf 747672308289945608) (lf 5033287691)) (node (lf 3288719377) (lf 927851487487967304) (lf 11140382756) (lf 3288719377)) (node (lf 114912858300615) (lf 9298113862040845713436) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 8043735291414593568844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907356971112272592904) (lf 756694357259911184) (lf 7453367388276404027404) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 684626313969074192) (lf 137455329034356) (lf 12416622761)) (node (lf 134704738771155) (lf 810742502201327656) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955257345633878072) (lf 1062926486531309580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945329673) (lf 918841536836894748) (lf 8707754993589701623822) (lf 48929945329673)) (node (lf 1056825) (lf 810733705034432536) (lf 1108019656671526962) (lf 1056825)) (node (lf 138003407855819) (lf 9298077842039919706156) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 14093533217) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154452519) (lf 1144008874291871788) (lf 8707773011286746021908) (lf 3154452519)) (node (lf 114912455614661) (lf 9298239960631389061144) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 1135019268364009548) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 1157560357721391178) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 630578717038575624) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 109964250480712) (lf 747680004066017302) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 7527028272577902870556) (lf 120410416455883) (lf 120410416455883)) (node (lf 860199) (lf 7822320307239519846454) (lf 860199) (lf 860199))) (node (node (lf 95118293049483) (lf 3408241) (lf 1107960283043528712) (lf 95118293049483)) (node (lf 20535787571) (lf 954876383787122766) (lf 137450094542886) (lf 20535787571)) (node (lf 7583965263) (lf 7822203200455068467230) (lf 7583965263) (lf 7583965263)) (node (lf 204517216788564) (lf 1144034160575987798) (lf 204517216788564) (lf 204517216788564))) (node (node (lf 15944596496389) (lf 1134996725959720976) (lf 9224434963340837355532) (lf 15944596496389)) (node (lf 4094124061) (lf 7822131135164449013776) (lf 1107994367903711268) (lf 4094124061)) (node (lf 65426915254355) (lf 9298059825442386935848) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067229403) (lf 882786895388745748) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10478164982626875768844) (lf 900809546275553310) (lf 9002686729286012026900) (lf 10478164982626875768844)) (node (lf 1614019) (lf 810742501127585816) (lf 9002956972751445442630) (lf 1614019)) (node (lf 16980353243) (lf 918833291707645998) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 17247830052) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 82472499068936) (lf 4764803079)) (node (lf 4094009381) (lf 837769597188259894) (lf 945838390623223830) (lf 4094009381)) (node (lf 100344827939109294114947140) (lf 6862972507520915324956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 8043735281518988918842) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 3506553) (lf 9395535884) (lf 25840603766799)) (node (lf 65424633258023) (lf 136350381572182) (lf 135253084520516) (lf 65424633258023)) (node (lf 14027399313) (lf 7379517371482252951582) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 1157502079175065608) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954848893111279762) (lf 878304192119652376) (lf 107761669537806) (lf 954848893111279762)) (node (lf 1564735) (lf 9297933711458680799248) (lf 882796793409601574) (lf 1564735)) (node (lf 5973401673) (lf 9372080988917983051816) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 1157532866440626198) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551960966121102950414) (lf 98967322124328) (lf 891794094777729044) (lf 10551960966121102950414)) (node (lf 8412670172896167502018) (lf 1144013271600185368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376054815) (lf 9298239972726016966702) (lf 6376054815) (lf 6376054815)) (node (lf 3293461) (lf 17247830066) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261177481) (lf 3440975) (lf 9127657480) (lf 110512261177481)) (node (lf 3154436111) (lf 927843788759089210) (lf 9224263832052555104278) (lf 3154436111)) (node (lf 130306960629901) (lf 7822320292945868685340) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399170220) (lf 7822347338732888768584) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 783713206245908618) (lf 3383707) (lf 1062926485121433612) (lf 783713206245908618)) (node (lf 1107989974220062870) (lf 1144052854756982908) (lf 129756465823826) (lf 1107989974220062870)) (node (lf 64327403610195) (lf 900806792664645662) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672183) (lf 17248124940) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777044239291965446) (lf 878288799225069596) (lf 1107963581577854990) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 7600959357463881646096) (lf 1062957271447273522) (lf 12819292319)) (node (lf 1794139) (lf 9371765739143089799212) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577470046) (lf 13153894433) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1319071) (lf 107214464712748) (lf 7305793440084505690132) (lf 1319071)) (node (lf 44535120453701) (lf 7822347312344609701912) (lf 44535120453701) (lf 44535120453701)) (node (lf 729169) (lf 981886985428484154) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 945864778902454305) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624270987) (lf 3391835) (lf 7748380183268449107976) (lf 13624270987)) (node (lf 7583703085) (lf 981894680869027912) (lf 13556596772) (lf 7583703085)) (node (lf 114912858267791) (lf 9298239962830412316700) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161131920359472) (lf 9371927886321861476428) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 107214464483344) (lf 9002893890470824935436) (lf 79724190736521)) (node (lf 16711622825) (lf 6346382602065745772560) (lf 91266444738596) (lf 16711622825)) (node (lf 121510330785941) (lf 819754099502661672) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641107641) (lf 1157507577135939598) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107210760) (lf 89620667351068) (lf 7748542316153569624078) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 7600761203478323494936) (lf 9076689904751377694788) (lf 1564861)) (node (lf 1126021967399051466) (lf 9371900847131911159852) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056889) (lf 2105448) (lf 1056889) (lf 1056889))) (node (node (lf 3691307015) (lf 900815593925050414) (lf 1098959680724336660) (lf 3691307015)) (node (lf 119310502125705) (lf 6346391615862070296604) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 1135020367875637326) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 141301337882706) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 630578721601978376) (lf 1409359877)) (node (lf 101166882300070) (lf 116560313475156) (lf 945838390623109142) (lf 101166882300070)) (node (lf 8043708269824413548682) (lf 9297915703657241051164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121098345) (lf 7822347328837284118582) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479126669) (lf 3506545) (lf 8707502790911056789516) (lf 112710479126669)) (node (lf 103366442524820) (lf 1135020366734786638) (lf 14093533234) (lf 103366442524820)) (node (lf 5436448785) (lf 9297942726354516951070) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 9298239996915272777818) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039678521843716) (lf 878287699444989976) (lf 6124985643284297842702) (lf 1243039678521843716)) (node (lf 8389107741) (lf 9150296708473952649232) (lf 1098993765584617508) (lf 8389107741)) (node (lf 65426781003847) (lf 9371864816135868874792) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663513306) (lf 945844442366623764) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 103914386137229) (lf 927831144039825438) (lf 9932521492) (lf 103914386137229)) (node (lf 1613893) (lf 774702704563159064) (lf 1107994367903989830) (lf 1613893)) (node (lf 14832803997) (lf 1135006073821823022) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 141304022384676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3490121) (lf 7231799291609604079624) (lf 2617434119)) (node (lf 59926403915789) (lf 927848737836482614) (lf 1107967979624480790) (lf 59926403915789)) (node (lf 130306155323595) (lf 918833290499686428) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 1144016568389910586) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 81605370723237347941498886) (lf 3244411) (lf 111060070252556) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 1080983768276009050) (lf 13288407110) (lf 93696104730989123407757334)) (node (lf 50033618231379) (lf 9371765731446508404766) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 88519813136392) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 927831143637172248) (lf 9530310670) (lf 1237015)) (node (lf 8523341883) (lf 837768496401563664) (lf 9076689888258703278118) (lf 8523341883)) (node (lf 8120901717) (lf 900818893063913516) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 141297311350806) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122606218043535) (lf 900812295390167080) (lf 7231871355800711905300) (lf 122606218043535)) (node (lf 1026937276964839618) (lf 819738700836945944) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967070927) (lf 900819993112412214) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 891820489163980868) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109962438246537) (lf 3195219) (lf 137448081276936) (lf 109962438246537)) (node (lf 105015105872015) (lf 981891933633462330) (lf 8707809041183276679190) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 7822338307344378200092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 9298113886230101524552) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837191354310794) (lf 3506559) (lf 747674510937079820) (lf 927837191354310794)) (node (lf 8120639543) (lf 6346364587667236257808) (lf 15838576744) (lf 8120639543)) (node (lf 64327135158293) (lf 9298113863140357341214) (lf 64327135158293) (lf 64327135158293)) (node (lf 136356019716278) (lf 882782501436162060) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 819742003801809042) (lf 98966986522652) (lf 891790796242960398) (lf 819742003801809042)) (node (lf 17114325151) (lf 9371864802941729341456) (lf 1107994367903711282) (lf 17114325151)) (node (lf 12765696389844770185298) (lf 8855274919476792344620) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14093889002893308837950) (lf 13288128545) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1368227) (lf 918828892922937388) (lf 9002893894868871446548) (lf 1368227)) (node (lf 57729796874311) (lf 9371873814539030609944) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827037) (lf 954873084245606472) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 141300532576326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143932939) (lf 3375457) (lf 9224119709167897591816) (lf 42333143932939)) (node (lf 11879702701) (lf 1135017068199903304) (lf 16375513124) (lf 11879702701)) (node (lf 113813078204559) (lf 810740302506950686) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174948529) (lf 8855392031758801862734) (lf 16174948529) (lf 16174948529))) (node (node (lf 114910844559503) (lf 900809545336029200) (lf 9076689873965052117004) (lf 114910844559503)) (node (lf 4228341811) (lf 7600761199080276983824) (lf 129749620244516) (lf 4228341811)) (node (lf 134704738771141) (lf 98967321493544) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315055288) (lf 1157516373229092878) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119307280507029) (lf 1134996726765027356) (lf 945833994053369870) (lf 119307280507029)) (node (lf 2105535) (lf 6346391613663047041048) (lf 9002920942854914785348) (lf 2105535)) (node (lf 6241869909) (lf 1144008871808516140) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 16375881844) (lf 2105593) (lf 2105593))) (node (node (lf 100066833784994) (lf 95668451065902) (lf 10066624534) (lf 100066833784994)) (node (lf 7969930299079227113608) (lf 7379409283991684235292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 1135023666410520660) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 1098993765584617505) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 2483134469) (lf 3522881) (lf 78074452492296) (lf 2483134469)) (node (lf 101166882300040) (lf 119858848358490) (lf 7305658333195195957270) (lf 101166882300040)) (node (lf 1679437) (lf 6862963500321660567580) (lf 1679437) (lf 1679437)) (node (lf 8121032745) (lf 9372062982216054931510) (lf 8121032745) (lf 8121032745))) (node (node (lf 918820095555379338) (lf 3309941) (lf 7453151215494289850380) (lf 918820095555379338)) (node (lf 134153036538004) (lf 981901280086278228) (lf 16509747250) (lf 134153036538004)) (node (lf 14027448525) (lf 918833290633904158) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 9372081016405773746266) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 774708756306296856) (lf 675618011847245838) (lf 99516339626131)) (node (lf 16980091067) (lf 756683908007133200) (lf 1126029657402867748) (lf 16980091067)) (node (lf 65427317907479) (lf 9298113868637915480104) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052310303523002) (lf 1098959680723755028) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 846764701413179532) (lf 981874339568369694) (lf 115458653700116) (lf 846764701413179532)) (node (lf 1459212463857270853) (lf 819754098428919832) (lf 9076743951245441122378) (lf 1459212463857270853)) (node (lf 9298154428528259072156) (lf 8043618181331607306286) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178765) (lf 945847192018108454) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 9076473698983914684424) (lf 13745036271623)) (node (lf 129754989985965) (lf 1080963977066709046) (lf 882787997316579350) (lf 129754989985965)) (node (lf 112713566560397) (lf 1135006072613863452) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 9371927876426256826426) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113809185431691) (lf 3375485) (lf 134149814779916) (lf 113809185431691)) (node (lf 135802505322663) (lf 1144034163059310682) (lf 137452242026566) (lf 135802505322663)) (node (lf 120410819158163) (lf 7822257243650597011486) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 909815644542287880) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673863) (lf 981874339165716504) (lf 137448483930126) (lf 30238247673863)) (node (lf 4228243487) (lf 1144013271063314448) (lf 9002956955159259398182) (lf 4228243487)) (node (lf 8120901657) (lf 98967589929004) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 294945) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581619609750) (lf 92369916182568) (lf 747678908983590932) (lf 999903581619609750)) (node (lf 5839069255) (lf 8043618169236979400728) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 100067638427702) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 107762944901188) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006739467) (lf 3342675) (lf 945830694041714696) (lf 1006739467)) (node (lf 855780697969049742) (lf 1144016570873266234) (lf 1098960780235964438) (lf 855780697969049742)) (node (lf 43435743043599) (lf 8855364982673246896156) (lf 43435743043599) (lf 43435743043599)) (node (lf 16107815086) (lf 9371927884122838220872) (lf 16107815086) (lf 16107815086))) (node (node (lf 44531361898509) (lf 734172510832263184) (lf 76972793675788) (lf 44531361898509)) (node (lf 12416639157) (lf 7379382255796850196496) (lf 134156257230956) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 9298239963929923944478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393833) (lf 945844441829752844) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100066162565266) (lf 878304192388087836) (lf 1107963581577969678) (lf 100066162565266)) (node (lf 499761) (lf 9372080975723843518480) (lf 115455700910130) (lf 499761)) (node (lf 138003542139083) (lf 8043681230626878980140) (lf 138003542139083) (lf 138003542139083)) (node (lf 17114816735) (lf 13556596769) (lf 17114816735) (lf 17114816735))) (node (node (lf 160531382312964) (lf 981879287706239020) (lf 891794097059708948) (lf 160531382312964)) (node (lf 99135754527527676485877828) (lf 9298113859841822457880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1826977) (lf 1144024268595511368) (lf 1826977) (lf 1826977)) (node (lf 3227941) (lf 945866983227408458) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 7305793433487435923464) (lf 42334217707533)) (node (lf 11879686313) (lf 954875284275494988) (lf 107763280150566) (lf 11879686313)) (node (lf 14966972615) (lf 7527046288075924013086) (lf 14966972615) (lf 14966972615)) (node (lf 16443662547) (lf 1080980466318360660) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 927831143100301328) (lf 9002920912068589207564) (lf 7674638256168252850316)) (node (lf 12752224443) (lf 9371648630159615164432) (lf 945863679390810148) (lf 12752224443)) (node (lf 134705007206549) (lf 819747496929968168) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827377979451) (lf 141296774479886) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280490633) (lf 878296495940796446) (lf 9076897040647423164430) (lf 119307280490633)) (node (lf 2105533) (lf 7600770210677578252312) (lf 1098986069003403332) (lf 2105533)) (node (lf 6241820749) (lf 9150666019036560490540) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 16778535034) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174565) (lf 1116988376039227438) (lf 108861718052886) (lf 31338833174565)) (node (lf 972891882211803272) (lf 711654508803112988) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1597603) (lf 138550545711190) (lf 1597603) (lf 1597603)) (node (lf 3522863) (lf 141303753916520) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1204363) (lf 3309875) (lf 1108019659557224564) (lf 1204363)) (node (lf 57727649128457) (lf 102266662314042) (lf 134150485868566) (lf 57727649128457)) (node (lf 1486230763086635018) (lf 9371657643955939688476) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 134156258156740) (lf 1144052855897833596) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 86321394720907) (lf 3309933) (lf 9076689871766028861448) (lf 86321394720907)) (node (lf 16174686353) (lf 1117004868713644108) (lf 129753513033766) (lf 16174686353)) (node (lf 1712209) (lf 7379481342685233922078) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 9372026969911710318676) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 1107962482066784268) (lf 14161207443)) (node (lf 16778772667) (lf 7379409277394614468624) (lf 945864778902454308) (lf 16778772667)) (node (lf 9002984002601856041108) (lf 7600959370658021179432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204713140467) (lf 88520618442772) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7969822190145161560200) (lf 819744752982736926) (lf 7748308132271480815636) (lf 7969822190145161560200)) (node (lf 2105521) (lf 810740302104297496) (lf 9002920943954426413126) (lf 2105521)) (node (lf 8389369885) (lf 9372080991117006307372) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 141300532297764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 6124985639985762959368) (lf 1006706695)) (node (lf 163831125229578) (lf 138551552802940) (lf 882787994900512790) (lf 163831125229578)) (node (lf 59928820162629) (lf 8043555121041219354652) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 9298077849736501100602) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204107) (lf 3424633) (lf 7305586270103599759372) (lf 17043571204107)) (node (lf 34638307680279) (lf 119857706909782) (lf 13154189380) (lf 34638307680279)) (node (lf 16174948557) (lf 1135006072748081182) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 141301337702433) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136316053) (lf 107214464548888) (lf 9529753614) (lf 117110136316053)) (node (lf 16980091053) (lf 7822194185559232315408) (lf 91266444836902) (lf 16980091053)) (node (lf 103367511432038939215052822) (lf 9371927866530652176424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419804) (lf 1157516373765963798) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 137448886583316) (lf 1302559)) (node (lf 125907840344261) (lf 98966247751704) (lf 1108000964973756498) (lf 125907840344261)) (node (lf 6376087583) (lf 7600959373956556062766) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 141300532297778) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 108860778528776) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 900822190994817082) (lf 8707754997987748134934) (lf 1433647)) (node (lf 130306960629957) (lf 7527109337371195686940) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399366860) (lf 9372062984415078187066) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 113810124955787) (lf 3506557) (lf 882782497342259212) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 1144046259834699888) (lf 135253487173706) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 9371783745845017919518) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 675616912134291468) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984199) (lf 1135014318682636312) (lf 78072305188878) (lf 47832446984199)) (node (lf 12819325087) (lf 8855274904083629555728) (lf 891820483057057842) (lf 12819325087)) (node (lf 14564270233) (lf 1144013272942362668) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 11141128230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270365) (lf 1144006675268616232) (lf 945837291111596052) (lf 270365)) (node (lf 13423403202) (lf 8855337958876459368472) (lf 13423403202) (lf 13423403202)) (node (lf 761945) (lf 927843789899939898) (lf 761945) (lf 761945)) (node (lf 3473693) (lf 1157562556342026308) (lf 3473693) (lf 3473693)))) (node (node (node (lf 614411) (lf 3473751) (lf 7231871349203642138632) (lf 614411)) (node (lf 7583703087) (lf 954873083104755784) (lf 409636) (lf 7583703087)) (node (lf 14027448523) (lf 9371900838335818137628) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161132188991568) (lf 9298113888429124780108) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 82209907429036952849072140) (lf 774708755769425936) (lf 7748515293456293724172) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 9297843639466133225488) (lf 137455463252086) (lf 12416622745)) (node (lf 119311307530389) (lf 7822194198753371848744) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554777) (lf 1157554856002420748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48932092846101) (lf 927831143905607708) (lf 9002902898769591320590) (lf 48932092846101)) (node (lf 401441) (lf 6862891440528599253016) (lf 7748524331441874059332) (lf 401441)) (node (lf 9224371956933029675210) (lf 9371864818334892130348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 14094180434) (lf 2105473) (lf 2105473))) (node (node (lf 3691323431) (lf 98967724777518) (lf 945837292588253204) (lf 3691323431)) (node (lf 119310502125765) (lf 9372026936926361485336) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1144026467618766924) (lf 1777873) (lf 1777873)) (node (lf 3506473) (lf 1157562556744679498) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 6124949611188743929864) (lf 1597587)) (node (lf 97318121824393) (lf 112162266964044) (lf 82466727821334) (lf 97318121824393)) (node (lf 113813212455051) (lf 7600815248872875294748) (lf 113813212455051) (lf 113813212455051)) (node (lf 974919) (lf 900819986804178998) (lf 974919) (lf 974919))) (node (node (lf 112710479093899) (lf 3441009) (lf 1125974681821446152) (lf 112710479093899)) (node (lf 168229171806259) (lf 113260637110350) (lf 13153894450) (lf 168229171806259)) (node (lf 5436465169) (lf 8043564129339985739806) (lf 5436465169) (lf 5436465169)) (node (lf 204517485224020) (lf 1135039055815114838) (lf 204517485224020) (lf 204517485224020))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 9224470992137856385036) (lf 46731190542357)) (node (lf 8389107771) (lf 711647911733346320) (lf 1062960569982205988) (lf 8389107771)) (node (lf 65426915254295) (lf 9371846801737359360040) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067229371) (lf 891801246838079508) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10478164998020239958036) (lf 900827138461597726) (lf 9076473705580984451092) (lf 10478164998020239958036)) (node (lf 1630403) (lf 6715389545532692463640) (lf 9076743949046417866822) (lf 1630403)) (node (lf 14832853149) (lf 954862088726675502) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 141303082745892) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3408201) (lf 675614713312362504) (lf 1543626759)) (node (lf 3020201997) (lf 900819991971561526) (lf 82470351814678) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 819754098697355292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 9371900854828492554298) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789811215) (lf 3539321) (lf 9395650572) (lf 43432789811215)) (node (lf 65424633258007) (lf 138549404860502) (lf 137452107808836) (lf 65424633258007)) (node (lf 16174948497) (lf 7822239229252087496734) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 725157614459142152) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087250813074) (lf 900809545872900120) (lf 108861181181966) (lf 954862087250813074)) (node (lf 4228341815) (lf 9371720687753653223440) (lf 9002893904764476096550) (lf 4228341815)) (node (lf 8120901719) (lf 810743601981407276) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 1157533965952270358) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10551960982613844549654) (lf 107214464679976) (lf 945837291111481364) (lf 10551960982613844549654)) (node (lf 954875284611965122) (lf 7379517368183718068248) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604047) (lf 9372026949020989390894) (lf 8523604047) (lf 8523604047)) (node (lf 3326229) (lf 141303082745906) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261243017) (lf 3457359) (lf 129751499767816) (lf 110512261243017)) (node (lf 11142112670088899641358) (lf 954865386523361338) (lf 909809595080851478) (lf 11142112670088899641358)) (node (lf 8707854109071898132676) (lf 900805693153017884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 8855365006862502707272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 927828394321764490) (lf 3408255) (lf 1107962482066227212) (lf 927828394321764490)) (node (lf 1515577) (lf 1144052856904466556) (lf 134154512400466) (lf 1515577)) (node (lf 51132995625029) (lf 8855337962174994251806) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310421687) (lf 88520081571852) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615582834835) (lf 756694358065217564) (lf 747675606824828942) (lf 100615582834835)) (node (lf 17114325175) (lf 7822320286348798918672) (lf 909835981346619442) (lf 17114325175)) (node (lf 52232909905995) (lf 7379535393577343860780) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093889002893577470014) (lf 13154656324) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1319069) (lf 819749701120606252) (lf 7748515297854340235284) (lf 1319069)) (node (lf 48933166964805) (lf 927825091894034456) (lf 48933166964805) (lf 48933166964805)) (node (lf 729121) (lf 1116994974249844794) (lf 729121) (lf 729121)) (node (lf 3408159) (lf 945864784204152902) (lf 3408159) (lf 3408159)))) (node (node (node (lf 111060205011083) (lf 3490139) (lf 747672311913824264) (lf 111060205011083)) (node (lf 3288670225) (lf 1080973872671359048) (lf 14093533220) (lf 3288670225)) (node (lf 14027448463) (lf 9372026939125384740892) (lf 14027448463) (lf 14027448463)) (node (lf 111225898279994892218925104) (lf 9372026965513663807564) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 9224254819355742208012) (lf 114908697059469)) (node (lf 16711622809) (lf 6420169578360718196752) (lf 1107976775717404708) (lf 16711622809)) (node (lf 134704470319301) (lf 900818892795478056) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284696) (lf 10805690382) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107194376) (lf 981874339434151964) (lf 909805197034340366) (lf 84628054252200188107194376)) (node (lf 1564857) (lf 7822122132363240767512) (lf 9224263857341322543172) (lf 1564857)) (node (lf 1126020867820241098) (lf 981879282807259180) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056881) (lf 15838576673) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 918829992434565166) (lf 1107966880113295380) (lf 100617059377319)) (node (lf 114912455598217) (lf 6420178592157042720796) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 1144027567130394702) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 1062964968028782625) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 8707493781512778776584) (lf 2483101701)) (node (lf 96768366002312) (lf 116561320247380) (lf 82470351699990) (lf 96768366002312)) (node (lf 927853687049044106) (lf 9371702679952213475356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161865) (lf 9371900852629469298742) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552868493) (lf 3539313) (lf 81373255860236) (lf 112711552868493)) (node (lf 134153036562613) (lf 1144027565989544014) (lf 852018) (lf 134153036562613)) (node (lf 7583965257) (lf 819754098831573022) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 9372026973210245202010) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86321931657363) (lf 734173610880778264) (lf 7305577264003856629774) (lf 86321931657363)) (node (lf 12685107381) (lf 9297870661063897497616) (lf 1108000964973576228) (lf 12685107381)) (node (lf 47834326425623) (lf 8855364989270316662824) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663513274) (lf 945837294265974804) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 121506572181645) (lf 954852741804097566) (lf 107762072190996) (lf 121506572181645)) (node (lf 46734412161093) (lf 810743600639229976) (lf 9076861042636729712710) (lf 46734412161093)) (node (lf 16980353229) (lf 1144013273076580398) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 1157533967026012198) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3539273) (lf 7305586267904576503816) (lf 4764917767)) (node (lf 130304007577741) (lf 954863187500105782) (lf 1125982378402398230) (lf 130304007577741)) (node (lf 114912724082829) (lf 954862087518715932) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 8855419042361449857082) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81605370723245044522893318) (lf 3277179) (lf 115458116829196) (lf 81605370723245044522893318)) (node (lf 101717107859607) (lf 1117012565295038554) (lf 129755660517446) (lf 101717107859607)) (node (lf 185823237144659) (lf 7379535385880762466334) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 1157532865501102088) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044108140551) (lf 927848735823216664) (lf 129751902421006) (lf 17044108140551)) (node (lf 4228309039) (lf 900818891184865296) (lf 7748542329347709157414) (lf 4228309039)) (node (lf 5973385241) (lf 918833291573428268) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180253) (lf 1157554856673509398) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592719) (lf 918826693899681832) (lf 7305658332095684329492) (lf 122608365592719)) (node (lf 1630279) (lf 8043600154838469885976) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 918834391621926966) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 1157533969039278148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109962438312073) (lf 3227987) (lf 74770146426888) (lf 109962438312073)) (node (lf 12819226791) (lf 1080966176089964602) (lf 9002956946363166375958) (lf 12819226791)) (node (lf 8707854107422429315212) (lf 8043699236229295472668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114456239) (lf 1080973869248593992) (lf 17114456239) (lf 17114456239))) (node (node (lf 1187857) (lf 3539327) (lf 8707610877302113878028) (lf 1187857)) (node (lf 3825541145) (lf 6420151563962208682000) (lf 16375513192) (lf 3825541145)) (node (lf 64327135043605) (lf 8855419026968287068190) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654621749430) (lf 891801246301208588) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 86871620378770) (lf 107214464581660) (lf 909805195020877838) (lf 86871620378770)) (node (lf 516153) (lf 8855391997673941401616) (lf 111057654333490) (lf 516153)) (node (lf 12765696389844770185290) (lf 9297996777246626889772) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 17114816759) (lf 13288874054) (lf 17114816759) (lf 17114816759))) (node (node (lf 24741763391493) (lf 927836092177694764) (lf 9224254823753788719124) (lf 24741763391493)) (node (lf 57729259986953) (lf 954846689658306584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827033) (lf 109963243077704) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 1157554859894734918) (lf 3522847) (lf 3522847)))) (node (node (node (lf 15944059559941) (lf 3408225) (lf 891787497708077064) (lf 15944059559941)) (node (lf 11879702697) (lf 1135017070347386952) (lf 16509747236) (lf 11879702697)) (node (lf 14966972619) (lf 810742501530239006) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011597390000) (lf 9298239990318203011150) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 97316510998665) (lf 900827137522073616) (lf 7748542315054057996300) (lf 97316510998665)) (node (lf 8254906427) (lf 7822122127965194256400) (lf 135247849472036) (lf 8254906427)) (node (lf 119311307415701) (lf 981883686088294440) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410180837560) (lf 882783596853862414) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119307280507017) (lf 1144003926019784732) (lf 1098956382189453326) (lf 119307280507017)) (node (lf 1548473) (lf 6420178589958019465240) (lf 9224281871739832057924) (lf 1548473)) (node (lf 6241869901) (lf 8855419034664868462636) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 17248977012) (lf 2105585) (lf 2105585))) (node (node (lf 100067236438178) (lf 981880387217866798) (lf 91269531746326) (lf 100067236438178)) (node (lf 936859236700815496) (lf 7526983236581629083676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876131) (lf 1144030865665278036) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 1108000967859552338) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 7305550239107557474312) (lf 4630618117)) (node (lf 3959808045) (lf 119859855130714) (lf 7453232285785140805654) (lf 3959808045)) (node (lf 44535388921925) (lf 7379472334386467536924) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047028777) (lf 9372080996614564446262) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 3342709) (lf 666609717644263436) (lf 918828891648401546)) (node (lf 1098981675520925844) (lf 1080980469741125716) (lf 16778215474) (lf 1098981675520925844)) (node (lf 14027448521) (lf 927840489888661534) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205973) (lf 9372063014101892137072) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 878296495538143256) (lf 6124994650483552600078) (lf 117108525670547)) (node (lf 12685058221) (lf 9297915697060171284496) (lf 1108019656671526948) (lf 12685058221)) (node (lf 65426780905495) (lf 981877083784003624) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 1107974028952256532) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 981891931754414110) (lf 9932963860) (lf 990879889489035404)) (node (lf 1459208065542299652) (lf 837768496938434584) (lf 9224317903835385970762) (lf 1459208065542299652)) (node (lf 1826911) (lf 8855274920576303972398) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 91270270484518) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 9127100424) (lf 22541666230281)) (node (lf 129754184654988) (lf 1116992774085738550) (lf 9002893895968383074326) (lf 129754184654988)) (node (lf 130306960629963) (lf 1144013271868620828) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 9150666026733141884986) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938927759) (lf 3391869) (lf 135249326424076) (lf 96217938927759)) (node (lf 135802505322647) (lf 1144034165206794330) (lf 115462277578826) (lf 135802505322647)) (node (lf 133605361344659) (lf 837756397881344030) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440148023) (lf 1157540562082611208) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 981891931351760920) (lf 747675606019506190) (lf 47832447000599)) (node (lf 8523341871) (lf 9371765723749927010320) (lf 9076743931454231822374) (lf 8523341871)) (node (lf 14564368585) (lf 981883686356729900) (lf 14564368585) (lf 14564368585)) (node (lf 139104664395965) (lf 1318948) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581619609742) (lf 981877088682983464) (lf 9002758786880050085908) (lf 999903581619609742)) (node (lf 4899528711) (lf 9371783742546483036184) (lf 4899528711) (lf 4899528711)) (node (lf 17114587295) (lf 1135007173736103990) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 141300398358596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 106507) (lf 3391829) (lf 74773770305544) (lf 106507)) (node (lf 1450033) (lf 918844286085726280) (lf 1107967979624923158) (lf 1450033)) (node (lf 12322848423588720623686) (lf 954848888681562140) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139654084542638) (lf 9298239987019668127816) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 44531361898505) (lf 878287698908119056) (lf 1062926485121548300) (lf 44531361898505)) (node (lf 12416639145) (lf 7526956208386795044880) (lf 135255768875116) (lf 12416639145)) (node (lf 102762974726246480931749908) (lf 9372026940224896368670) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113643749955258445950943320) (lf 1157540562351046668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1253401) (lf 900809546141335580) (lf 9002893891570336563214) (lf 1253401)) (node (lf 499745) (lf 5829873772398985314328) (lf 1108000964973576242) (lf 499745)) (node (lf 122610245066955) (lf 7822338316140471222316) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114816703) (lf 13557309514) (lf 17114816703) (lf 17114816703))) (node (node (lf 160531650748420) (lf 1080958479508570156) (lf 9002902902068126203924) (lf 160531650748420)) (node (lf 99135164195684672269221896) (lf 1080947480969527320) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810649) (lf 954875283268862028) (lf 1810649) (lf 1810649)) (node (lf 3260709) (lf 111061479784522) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42333143932933) (lf 3514795) (lf 7748515291257270468616) (lf 42333143932933)) (node (lf 11879686289) (lf 112161125482572) (lf 108862791794726) (lf 11879686289)) (node (lf 122609439662223) (lf 7822194193255813709854) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 1135023662652112980) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 954852740864573456) (lf 9224281840953506480140) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 6346391609265000529936) (lf 107759119400996) (lf 137451705696443)) (node (lf 134704470204565) (lf 9371765736944066543656) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727731871803) (lf 1157560353694859278) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6789122479188201341064) (lf 783715955963707422) (lf 82473304375316) (lf 6789122479188201341064)) (node (lf 1515697) (lf 7822131139562495524888) (lf 1126007667170279492) (lf 1515697)) (node (lf 8389369941) (lf 9298239971626505338924) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 17249026170) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 1135002774548742190) (lf 111060741341206) (lf 22542605918217)) (node (lf 1663051) (lf 8043492070646436053020) (lf 1663051) (lf 1663051)) (node (lf 133056209371298) (lf 139650057355350) (lf 133056209371298) (lf 133056209371298)) (node (lf 3162419) (lf 141304022384744) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p39119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x386c3b98e1f0bda178ca5e862d0c5635347099427114e52b422c8071012e026459f8c45039609cc2c383151c321e843c694bf8f860642a13c7710eee386c3b98e1f0c56384c3168d4d07ba1dd470e8a43148a17a41c4838707060df416d94bb1776061ca0a82450206509a453cec10ee21dd470e8e170a6a1dcc70f86890ece1b94453878f0f461ddc70d94bd0c56384c3168d4d07ba0e1c1be94b3048a38660388097167e072c70c54bd87ba3fe2a5dc2d905b633fc0278bbaa96709c41398cff009a2cfaa56c3dd0ee21ddc70d87731c3e0e94709862b1ff1386624d80ea87bb1dc41c1837d07ba180414b8dc087bb1dc43ba8e1d07ba14bc70c43dda9661ddc3b98647295a1dc43ba8e1d1c3e17a42f194bd021652ec34386891c2e3704280812702520e541d28bbb188a38440e48587062a0f743c687c3031d0f763b887771c36125c3ba8e1d05b607243b387b7105e22940b583dd0dc6147c70c54bba97a042ca5686290ee21dd470e87771c361dcc70f87670bda0e241c394bf188a071c2c3831529761cbc1b082d905b622fc4638cff17761e343c9888d0f9219bc0c98497093601c47088b3f009e0402a5fd4bd02161ddc3b986470c9252b431487710eea387470d876729821b9445388ad0f1e1e4c44787bd297e2eec0e4816f007652dc59f94c384e6126c33754bf8ee252faa60c2db177652fe0918dc0a97b52cc3bb87730c8e19243b885e307120df4a5e94bf188a02640d254bfa95a18a43b887751c3a1ddc70d87731c3e1d9c2f483890706161c18a872f297622fc1b082d905b61e3467f8bbb111a061c337804f092e3842a5ec7710eea38743b98e1f0bd2178c34386890a0a385aa5dc3150b0e1b9439788a52973230445f54b78bda0e241c38097020152d63f0882790e6209aa59c7770ee619243b88a43148a0e0ca5994251b8152ce33e85fea96322a446154af8f2a1efaa56c7710eea38743bb86151c3552ae37f8f7e9f1f3b9c1178f8ea953068c62254a780ca101aa52c2f927b9528e3bb87730c8d528625d8859800a216444487829c5b0be4716549f8aa212e2a4ec2f90519526e30f83a0a9331dc42dd85f0a92f163c0d15495868e06faa49c57b0b425232a48c52f0eda0b5419b86bf291f0dac371944d102d51ce2529472a91b512c0c9548b8ee2196aa44c3750bb606faa43c1ef04b951162e9944509c1520e2e994830ea152162e99403290750f443a5471839e163ca3848cb8f2e232ca01548184ee07bc10d547f9196233445e547d863651ee0e781a0a89f073c18d8343071538861a5944e9c1338240a28e20a8f3517c2b453b186fe0dbc9d854778cf617faa3ac275048151ce1d283f4a8e316d42f8546f8a7e1412a36c38d093e16d478494570be2103429f83b4a8631ddca18546b8cfe0b1aa34c3a50b22114233bc7770ced3c262c4858b07693c1e7848f070715519e2068484a8cb1dd42a286f6a8c720541b554618002145c1e15457893e515c2f8545f898613146d3c6830ad9332666480b1015e321a664ccc9015a369aa2ec38d076550fea1f836aa8b7075410954598cf21b4a0ddc1cd0375515e1f38484a8ab0aac8e0545385f20a3aa28c7951101513e0f782c2a89b1e3c453544b8ba61f0c4608876a88f15d42d09446a893073c2cc80990345511e29584b50ba6136ca22c8772887230442f487d8f2621f42e954418bae1212424c87f109150fe409943d919a232aa1dc40d0ad11ec645987b0a873084c0fbc1d503ed50de2a286f4a86b12cc08454338a6a1382a18c4ab0ced50be27f8296a85b3b44767838a9f2b09f418f823a9f273e4c7ca838aa8570744a0a85e9071550a633f85fea84f02440085425863e0a5aa11c31f04fa0e2a0bfc1d102fd06e60e681b8a8430e941fe541f8f920dac3c9881aa83b16e42b4541b86860bf2a0cc8890fe14f1e9e38224a82f180c2ff418583a2151c0c2541583a20612a09c1cd068e06e2a08c83b10ad503e1c6839121c91d563b485ab0ea950360828010a8171d5c36c43c5871e0f12a04c7570cb1501e42388930f8d50163b485af0ea9500e3b48754a80323043e153ff8ede19b49fec36b1122224c40c48b590ae218e45088b490b72334431484b919a212a1e4c38f07911e1e42d868f0f0e2272441c8b111054fee11187eb0ef6220c31a47b391121eca9fcc681278120b6439882c8eff1dfc00253f780ce102c9fad3c7044d1fd6031824d044d1e2e3c587f4a7e71fcc3c2c0050f0e1e129f7c7750ee24fbc9f8c67f0da14fbe30893ee8f3f22cc3cf53ef8c1a3ff2415c82b1166215241dc8a11075208641088b10ffd4fb601281de8fdf00943c0c7ef03b61e043ee47e38f161f8a9efc7770ee64f7a9f5c391087a0ed29f4d3d70fd54f9e9e18852a77700149dd81de8f5722c43d553db851a4f6c25c53e590e6216a9f1c88910b14f860818010a7bf10ec32353dd89760a3c9edc85b10e6201a9ecc7ff27af22c43ec53d5823a00423cec8b10f394f4e4448804a7a31024002883b11421dfa9e7c06901a14f360338408a79700940ed53c9a78a0e7a9e3c7f3107f21cc41f53c590724f0e4588820a7831dd43b886d0a77f01a407680d0a77b00149ddc7d911621de29dcc06900214ede01081dea76b22cc41553b391421fba9d8c1d504b94ebe24b82710c4a19b29d6c1ef0429) (ReplayFast.packedGroup 6 0x3c0472186ff1d2d3c9ea6e8f2729c23bb43b8877729c7120432c54e18eee1dc41c38375014a093412e8daea9bb3c9c3098f2e9d531ddca4547cd839205bc07587a38f7222a43d140e580e20394a6e87770ee22b143b98ea1158e1dd474f87670bda178c00887cd00d63aa40858c6f038e161c18a94b50f8a1f243c7879310c2231ca6f8f770e5e2cfc314844f1d220e5427f852f09c23a1aa6fc7730ee21ddc75087751d3e1a2474381271c0953763bb87710eea3a7c0a794a39d2206ac36b86bf1ef520363ca880c8f9b039409a80710eee1dc45628ac7071200440348ea9291231bc66f94a31d2216b43b987710eee3a8418a8587038e1d9c1be837503221f043e487970f261f3446381af0e560ccca6dc6f929b30c0c72154d7919a202aa6ac2fd1c85528e3b8877707060df4343900185323812072c38707060df41ba80e528553aa63b987710eee3a843ba8e9f0bc60e241be808f011a0684522864d167e360409286311d0e1a2480040e58eee1dc45628ac701ca00441c483830bd2060c3b987710eee3a843ba8e9f0236046474386b30d123dda42fc56b0df21caa072c389070617a40c1810b0ee61dc43bb8ea10eea3a7c2ed837500d2070466f80e518de0494754808f011a3a1c522864d1b021a24318900081cb071403887730ee21ddc75087751d3e1d9c1be8587062a52d43e1878d102a03946c0885f1a560b64134836b06720ccc0d5941b1c85217e3b887750eee3a7c02780491cc253545ad40e58ee61dc43bb8ea10b0e071403894b50f921e4c46387c30f1a20bc3d0831500d601a401d87751d3e1d9c2f685db070e0df41ba808901222d6c522849501d60394132826f015e36bc6958e7904ba013c24281ef1cc20edc11e853907c218a4a51872f0be61b7442f8f7aa9ab1ddc3b887731d42161c24c87670a72071c43b85d30b5a3a42a69c7730ee21ddc75087670bda178c2ed8389070e0e0ca6680710122023c034808b00d63604637948916b6113c189826b038e161c66f84990c52533c74b856d0df21cb445f878d29a308743d0803b01d5533e0e385a72897512c0c854cd8eee1dc42f685e307120e1c228806d081e03f4a448e7916b6337c0578ef0a9971d9c2f685e30f8622fca5a872f00e253263148458a98f0b6c370816f115a531643f87bca98301b400854bd8eee1dc412c865aa9771ddc3b88658a96f0ce41b554b5862a064a725c105098920ce72588331f6e0f5c7df4eb78eee1dcc30086489a1f1ddc3b88d0f0c423ada687c7770ee2343c73054b3a95a21d23d2c7b9115221e23c8c7910f4952c63ca8870a95b23343e654a9a9622182a13c6e50c121b827f9c38d0c060ed270cc16f1a9a064a59fce19148a2cfc7fc94270eea1dc47f954278c12400aa10c7750ee20e0c1ba82c51fe719e43684faf82e2040c0ac4ec183aa0852725c83307b6392a737cfd71fe614548014d678eee1dcc3b88d671cde3a8275dc551294939a67d7900307060dd47344b3f8ee61dc475d862b0c5e2cfc6c34ebb8eee1dcc3b88ea1167e359a75bc6271a55343e3118d0e9d531dd43b9812502461aca739c7730ee21dd475187771d4217b42f483fd1cc618840208ec09ce31afc7484e6f8c5e361a6b3c7770ee2359a725c3d31fa9386e3bb87750ee23a7c5f38d2b1cc2189c0228ec09acf18ac3188d80823f1dd43b9811f023a1aca68acbcb073d33fe1c1837d285e0a5262dc3a3179752d40ee4a459c362cfc70d87710eea39c43b98e730eee39bc2f18389070e0e0c1be8d670c5a3fe431086231c96345410e803b009a2d545228c5b03461ddc3b88e6f16aa126c70d87731ce6359c3168ea9062609b43b38071013e2f2c075806b0f4233fc3c688bf0e5139a67348fa29cdb0a949ff4e69858a0ab40d54e298ee61ddc5dd864c9c3f0e7c70ed4b503b5386e3b88de71c26386630094a29c270e0c708c37d052d2f2e3ba87711ce21dcc739838306fa1a1c3448de71cd20a7c0858129024e316c5e581c70b0e0c540c9853d05b605bc6a6c7c311821eda448c791112133fe37c87710ee639cc2f185db06fa0dd4181856d1c521bfc7364c458d0e0a7a5ddc38706fa08ea59fc38706fa08f2522c189045218b403c80a31dcd217e3ba87710da520ce75d8eb707a23b023f4c89310651ace35985f30d590f763ca87e883571dc43bb8e1b0eea38740d58e110c423db20d5c7710eee386c3b98e1f0356384c31583dd1ee506ae0d5803b0bda17a4a1087710eee386c3ba8e1d188a33fc31182d9035600ec1ee87731c3e290c52287670bda17a42f183890706385c34485350afe1b94452878d10be38643168d4d296e2cfc01f8bbb030e5054085810309c20e542278cb508b138663b887751c3a1ddc70d8c4519fe188ca5e4cb580d60042622c1ab0076229e1c38383043906ae3b887751c3a1ddc70d83870706229c3118cff043a1dc43bb8e1b0eea3874453862319fe013459f804f177652eca5985e307120df40d58c45196a353403c94a8996b0f741c3837d048931163b987711c3e0f743bb8e1b070e0df4773862d048a35320d5c7710eee386c24d87751c3a14f40e485e307120df403880eb0f461e943c787910f72206443d816f02da042c0d581a1188906ae09a87730ee2387c3b385db07120dd42c383150ba60dac0d581bd1969229e1ee87710eee)) (q (ReplayFast.packedGroup 6 0xc542c381c701ca1d9c2f685e90bc60e241c3838306fa060ca6f810b031e1f243c988c70e5e18a412283368f731dc43ba87771d3e14d43b98ea10d1206b406f8135062a161c0e380e50ece17b42f485e307120e0c3cb8be70306042c0c787c50f921e3c3c98861118e1384397839508a2291459f842b1dd11e5e29a81c705b6043c3bdc16f1a9a063a0d6c3ff01be04d43bb87730ee2176c1c4838306ea06f466f81ad1d2e1e5c5f3813903561dec7bf946b0e291dee3b987710eee3a841be83750ef51e5e3b8877706ea176c06f8135071206f466f85a70ee63a8418a8587038e17a41c1837d0306042c0c787c10f2e21ac2ab877b8df21bfca6c41ad81be04d43b987710eee3a8418a8587038e03943b385ed0bd2178c1c483830ef62f9c0c1810b29be063c7bb87c9167e1e4c463872f035a53223bdc7710eee0dd42ed80df026a0e240de8cdf02763a420d6c3150b0e1d9c2f185db0d0e18147d1885e81bf1dcc3b887771d42161c06f878d0ece22fc0d686291c0a0c5439786871c2506b607287770ee20e1c1c1837d06ea09146c0877b035a08c4a1641ad8ef61dc43bb80e506fa0e1c12281ac8ef71dc43bb80e506fa0e1c1228f8f1b010cde22a8d671489081e1c1837d053106b61198d8081bf1dc43bb81c701ca1dd474f85ed07120e1c3db80df17ce14f416d816d007604045ad81a1807e1ee206fc7710eee38144528ac5158e1dd474f87730bd20e241c3838306fa0dd406f818328560464a6f81271e723a1c59f853503420b6416a8d2b0356013c1638e61002219e4a6986050d5106861c483830bd2060ca6f83750ee21dd43bb8e9f0ece1b8435a82c71ce206aa06fc8a501ca1dc43ba87771d3e1d9c2f68389070e3a4429780df16b6040410380491a560b6477181ad0dc5037e3b887750eee3a7c748852f1c0a21dc3e787731d42161c0e380e50ece1dec0d0835705b20b5469581ab0fb205440b88cdf0b5a174c0d980df01ba3ab20d0c8a50ee21ddc70287751d3e3a44297877b102a1dcc7508315038e1d9c1be837506d60684a6f86e10d7e06ac0a88cdf066653520d0c815038e1dcc3b887771d420c543b388a50ef60dac43b87d907120e0c2f4818701ae1dc43ba87771d3e14bc5628ac70ece0df402a83370022068414c86870dc10cde3b887750eee3a7c29787731d42161c0e380e50ece17b42ed833719be16b419e85d31b5e12542478a451cf25334064840f07d2121219bc7770ee2176c1c4815103560cbc19b8e431b5e0314a4a47d987120e0c2f4818700761dc43ba87771d3e14bc43b87a10ee63a842c381c70ece013c73084990ba603a42d680a52912337a3dcc8a71a551dee07287770ee209bc1358d2b1f2a3602103c0490096343a0d6c8770f9e1dcc3b887771d42161c0e380e50eea3a7c3b385ed07120e1c35f81ab02a2337c2d685d3035a029406e80fd16b506863b887750eee3a7c0a78e910d7e06aa072c7710eee3814072877b0ee21ddc695838306fa384c14a81a119fd03963bd87b90ee21ddc6958207158a17b42f4838306fa0ff401d81f51c261a1c07282948f7b072470c40e58ee21dd43bb8e9f01ca2f9c29e81c90ece0e0c1ba810b0342531c35a82c68f73039402b8e1a8343042c3b887770342337c3ba8e9f01ca2f9c16d853d03922b143b98ea1158e1d9c1be8375026a040c0b580110f721e3c17e88171c860c3c199836b04de09a45ad80891b011dee1c18e1127de042c0fc87710eee068466f87751d3e03945f3853d03921d9c1c3838306ea1a1ca2c8cff0ef604e40d582c70d6a531c01d821c8ef71dc43ba87771d3e0b6c29e81c90ece05ac7948f231e5a1ef4012879303ba22b43ec86e10ef61ad43ff8e71051533fe3b887770342337c0728be70eea1dcc1c183750c0a33fc3548679058e06ac09c8e70a8b32cfc343810b0ee21dd43bb8e9f01ca2f9c16d853d03922b143b98ea1158e04d4081816b00221edc047878d18de04b42c3831509fe532a9f7c38306fa0a52800c7750ee25162738c7710eea1ddc74f8e711e753e8e3ba877309de19f43544f0186d605b440b880b91521ee20d0c80b0eee1dc45628ac707060dd40d08f01058e3c9e0a980109e03068410385db07120dd416081bc834306ac40587710eee2b1456381a100213bd640b836a83431dc43ba87771d3e39c40d0480b871201a4a4441a18bb60e241ba81bd026a081c0f087710eea1ddc74f80e517ce0b6c29e87731d421d9c2f1838906fa0dd40818f2703421a1c63786e10b0e0c5445188a50f2e1e3440588bf056a1cac19794da840f1ddc3b88ac5158e1dd474f8f011dea00441038cdf02a6528a103c7730ee21ddc750837d1e022b1c5628ef50022178c1c48103034231bc18a80e517ce3c9c34381350eea3a7c16d853d03921d9c1c3838306ea3e8c3c687b7102a22940b686e50dc200ec35a821b058a34ac0d58207296d3e8e3b987710eee3a841be8f01158e2b1477a80110bc60e2408181a118de0c542c380e517ce072403894be9deb1ddc3b9877107120e1c1ba80691dea0974a448daf19be02b45ad808b011229143268d6729c23e8a793c7710eee0e0c1be810320013c060728f270ee21ddc5f387770ee2176c1c4838306ea06f41618cdf027206aa77ac7730ee21ddc75085e30bb60df41ba806900d63bd49f783030ada) (q (ReplayFast.packedGroup 6 0x197240ec36b0ba6514440e481390260daa721c36b103e207271ac28f044e2016a0c88049c6712041e44e3180d203b404f47f7919a1fda714c60f2011389e08382c69c3b3bfc28f8eec8f071e0c00247938ee61dc43c94867909e224c4334e1b8ee61dc42b28714916f222445b4e19816202cc5874e139faa3ff428a8fec9c233da42a88f629a4f1dd43b880df1d36188c6934e058bc6176c2b64daf8eee1dcc06f8e950dfa38da6c3c7730ee2361c6c08e350df638ca6c3c7730ee2361c71848b58e0a22d425d4d879d161bf47464d818e021bfc08f4d7b8ee6291471386fb1c4935e62108f529adb354460e807b1645359e37d8d569a5b354c37e8d78810b006c0424c8f815e02c464747bf838e043c16b816e8d5b05bc1f086ad0f7d1a5634a86a30bfd34ae3b782710c4a19ba687c27f01f90fe60bd812e87ef0fdc2f383f89a0b1274a334cdf894a162c2f8466d8ede19b2639c4ad01f931c6133866a982f1a9c2c98744834b073c0d24bbb862a1cb259fd4ad0f6920562bc876b0b4e071418786ff066620543964b2f8c060ec257ec5d50bb2115245fc397092210c2453c5d3296606ca3ebc1c7061a063a3e6c1af0aaa52c43eb47c98a6204ec0b547c3839601ec2c281928f73071c188807903251ea633e8393020a13cc26347a785b614f43d2c5d30f4a05aa20ac06b08291e4e33f871687670ebc1d9860308a91e3e70e83a0823f047c3b9877107060df414b8e068f1b10f43bdc06b01391d9e3d486ad903e20da332c10f0b021ef21c4c895035b21fc3d341ab84e6126c073411f8ee21dcc703811f27dd04860d68f8c823f1dcc3b887751d462b3456780df0bda17a42f18b3f0242047c0d585f30c0a1804597844f07e601ac73180110c4204140818fd51fda3cd428b8e9283571dcc3b881210356047c6c387751d46037c2f685e907e6398c3108f8d1d6e06b61188ff88357048408f810b0ee61dc406f87750ece178c2ed839519be13fc7448eb70d5219ec33c856b1d3a3a4c25a8e6f1d4e3fb43329446824304845dd411982320042090cb3f02161dcc3b887751d462b3456780df0712176c1ba80710122025c5ae8273093606b421e8011020606f467181ab0cf2048474486ad0a6a04645f482db1ce600ec3e641218ee61dc40908e06835b1dc43b98b3f012e2d7404c8c73012201c406f849b04e6072c08587730ee21dd47518acd159e178c2ed83870706004408285691d3a15ec0c68f6d0f86188c46094d11a59047e59f88a700e2047c035808f011606b47b687730ee21dd47518b3f01be17b42f183870706188c3108d2d1cc608741f48eb7089d06b634380df0eea1dc43b38387070606b46388c2915fa09b4189862d0396126c3bd88bf0f1a1e8444680eb298600ec311821d182d06b659f810b0d0e037c3ba87710ece17b42f181c70b0e0c540c98cff0f8a18a4316878f089e3614430839509fe50cc6b6411f835a0e3c34388a7021601c43b987710ece178c2ed837d06ea004408f81051d6e34146c38c29062a071c2c381930f921e4c463872b0df20c042b587b89a0b34147b941ab8ee61dc43ba8ea307060dd41638e9303561afc0a28f3a9a0b08c47a04cff8b0e52d4635872e835b037c3b9877103aa2b344f294211d6e18b40d64cdf8c0a3e8a637c587062a1cbc0c78c6b918e311643f87c897cf19e42ff4b5b87d2015a597c5ed0bc63adc2ff860508b1229e4538ac786fa0dd417e4ac58c0a17fa453cac50fb2229a562c7730ee219ec38b48a786fa0e1c11d80df0ee61dc47248d590c5a3adc7c7485f8ee61dc42f185db0ada15a43418716902b23240d887958f2a1f5a3eccf7f05f23d2a3dcc7730ee2361c6bd94ab1ab103963bb8773148a19346b380e48ef71dcc3b88c730ece178c2ed872f0e5215e437c856d18d5091631182d927fa19ba103c0df0eea1dc472386231a0906b68008e6881cb1dc41c3837d1dce09040728afd01062cba072c07b00fa30a206fc7770ee2178c1c4837d01ca037c0d18c6e83430fa402940df81ca1dc43bb85ed07120e1c1c1837d06ea037c09a8207020250ac5ad8be7035a291403d81a11d5906b63b887750eee3a7c1c3837506fa0e0c06f8135040e50ac5f382db0a7a17b41c480e502022d6c0d687731d420c542c382450ef61a247438e0528d23984020833702160a7a3bdc2450bda03943b88777070e0dd41be838301be04d4103942b17ce0e240808b5b03423b0a122c5ed01ca06b42f1845108aa180c31487710eea1ddc74f838706ea0df41c180df026a081ca158be705b614f41c4810116b61dcc75083150b0e071c3b386871f461cbc45f878d10ee22943708e910a32147476f8ebf01c6174a103c1ad01be1dcc3b887771d420c542c380e5158e1dd474f87670bda178c01d87b91d0e09145f3853d05b6081c343877b148a51a422a84510c5213bc39788bf0f1a22943708e910a32147c1e38fd08ef7071c3b987710eee3a842c383150ef60644072838706fa020c6c0824101ca107471442078ee61dc43bb8ea10b0e0c5401d824517ce1dd474f853d05b60cdc08582071c091dee3b88777007609145f387731d42161c18a87751d3e14f416d83371c0a042c1c1837d188a1f0c3c688a50ee21ddc1228be70eea3a7c29e82db0ece509a19bc1c70ef509160d680df026a1dcc3b887771d42) (ReplayFast.packedGroup 6 0x524a749c23100ce3a4c1e3806729a60f22749ce930042005c1e383e929de40aa460c8c129f507c60f8828aa9ff0a8475054fd84460a2c12381f0a9f7182496554f98fba4ecc11254f7844a2016402828c859b0fa41e342c9859a0dbc1644e978c223a5aa78c4ef28b9534e22d840b0a9a534a74bce9729e153d6a4683a2a9e7041427684c6a9e3182497654578c0a515aa77c6831ea713c47254e9784623a5c21080251ea553b61e583c6a9d71fcc413883f073e53a676f8406a9cf0ab481954e5a9b6534a74bc6111d2d5386255853f07e5537e24f83f30a7e1302a6ec20120293a5e74b94d0a9b7156c2b085f0a9b30e141bd81cf03a6535611e80a2a9a71a0c1c98fa1098200341d485fea9a3183c3049332a99f18141d84e9791820ffc74b545789de0ed27d0c68309913a5e308860907920f1c99d8fa11f3e4cb423e84810d06515c2ad84e90981230674b88c09f473e8c25d54cda91a0e7aa65c40b282212e2a64c4d5096d531ea08840aa9870abc14554bf90b212daa5bc3c9078e116c1e593c9080d52d63c58222a9670b6c40e54b187ca0f12a55c49d07613ab600b8eaca9471f541b55497909e21daa4ad3e90445524e2108025073e3984411548da7860012a44c2c528e70b840ab48c18c222302a35c54d081151a611881dea8cf0934111545f98e21d4aa2cc3db208d514636e868c8f671ecc3c15449804e1e12a1bc785100e0a2aa19c0150f1150ae2a4812e914b2294a5c872aa84f11241da542390120a2aa10c0150f094fbe11893eea833145428c9212a7fb1284142867698df10842698c6ea7df081400b81daa7b30a840fb41f1854207c40fc81d8a75f102c804c45b079140061188425003a3d4e7308f529f4750449e64f538fba077a74bce971e77182494b4f3987d20eba75bc3c510ae116c41d840a9d5b00a43c24e978c12183c74b92b49d3b09640f94e979d6e0abc74e860924e208c475692a708423a5c0128e6108b6208c794c3c507960e7a756c2311d2a0a2c1f4880710064f947568e609e1312041e24e6180ce4ecc41d887b0446101c31982471cc13ba60108ea09d6f18243078eb725693b9e1508ec383ee07d412381f91d853ade304806724e208c477392a708423a5c012845b078a0f2c75b839e9dcf49c403382311dce0a840fb81f5048e07e411187eb27ae0762773c2311d2a0a2c75083e924061ffc01093d7233e07640b881f900ad3b7e1e5845b07893b0e3c082229d7f19ec399871a9d6f208c9d9887b044618cc12386630cb93ab625b8ea7883a132c1d74bbb89a62eea750c28b1d3f4f640ef4e9d8c12183c3639297256a0f241e3845b24e23a5c95383e91d293a5e11880670842009474984069d2b08c414587ff209a4f5c00b81de9d2720e442093d70f16076c710c22319ff07e412381f2958b0e3433d8ac498e321f446a4c6f80460e8a5ddc023119b12dc9f383a29183182494248bf8cd6224443b48b38b1615aa356c53b0d591f360e287cc848b09c412248b1838e5232454c1c729250ece1c683b28f4f07243d348a1838e33fa44dc57b299d226616f8e2091270e4ca2f46658a6e19923cbc5810f2d22260e38c6e8f7f14dc3df48858ede31c23e4c1c90f9121fe2be88be90e71dac5dd486f838e52d240fc2e528451b963b686e48dc71db437146df8eda1b7a0c8c1c70321063e0e3818e8317071c0c5418d838e06320c9c1c703251d463b487508ea71da43a9474d8ed21d323a7c7690e9d1b863b686e08e531dac39440eb839603aa073c1cb01cd19a63b786688ccf1dbc333466f8ede19ba0b7c1c902dd05a60e4816882d707240b5416d839205b2395c76b0e551cbe3b5872e8e4f1dac393472d8ed61cb2335c76f0cd5203e40f880e8ffb207c3fe47cb903e1f2a41ac87f10dd204643f88348fab21fc3ea478990221e22404c81110111ebe40887ae8f3720443cd47ad90e61eb2427c893109d211e44988468ff3224c3fc486591522192430c8a910c120c6454883090db230443648439182210a435c8cd10d52206444889a90f72284442479991661e6243cc8b11131174e44085d290ef21ec2e9487590f2174a40dc8770ba5206643a85d286d7206c1b5477990320daa002c77900091e263c480048efb1df40024e91871a4ee20d7c1c5035d06c60e281b081d3072c07441b3838a06ca695c4971a5534162da8d04982f1dcc60b4e8d8eea50da687c1d31a1d31ce0e98c72965f0e345974415872210520d5c1cb03551f5e2bd87d69c970e4c7254e8b871a3c22744c53f28e53a1e0e794969cf30734a4a4e73894a51a2738c2e5284904060e9810081ff074c07f43b1871a0ec207ec1d301f9067e0e7819e833b073c0ce41a3839e068a20bc391082d07060e681c0837b07340de43af871a0eba1dac38d076913161c984c489870e4c26144c187261302737c76f275d0eb61c683ac878f0e3c1e344c78726131a264c3930991104e1c8841288370e4420d418783a2061a0c0c1d10301060e0e8818283e707540f94419872210623a4c7730e911bde3ba86f683eb07540fa41f183aa07c237ac7750de91bce3ba86f28de31dd437846ef8eea1bba0dfc1cd037d1d963b887648e8f1dcc3a347458ee61d123a1c7730e851d063b987409cd30c94a24481784160dac40b87e591521f92731c28f100a0892730c66308b6)))) (q (q (ReplayFast.packedGroup 6 0x1dcc3bb88331afe1dd46c1811f0be61dc412393c11ae61adc32c847b1dfe116c05a48338c16048610381208bd30394a9d8fd10c163fb205ac11f0066018c3ba87730446360c3f6879f016e02d43078615068216cc139849b2a5e19b2208c87b0c65103e37c82070ee60e1c1be8375083201ac18182411a5a36046b343ab81be18ac08f438380da0352072c38329760eac20880e5040e0e1c1be823d0bee17d42f1837d01425034a3d438381ca386c1be837507060c0c3ec838706fa081c12085ed014a03f42f181a31ee63b341198d6c875703942f98419000e1322072ce1b0be61ddc3ba877101ca1b4c15087d90706522c12380631c6a3d2a1c1d4bb08f63bc2072ce1b06ea0df4a9d830301ca176c0de94bb081e103420e85f3040e17b42f485e3070e0e0c26484c1020a0eac16387d9030651ec22c94df047a026c65f8ed1195638244198fc701da361c70e8ef89da311ec7764cbf8bb60dd40de82070bda0e1c1c1837d014a03fc02b81f9197e3cdc7998f2f1e5a3c8c1e882310dad32fe1ba837d060632ac7048fc71eb63dec28f8d86995732fc655813f16f5039607294ba9aaf18ac6a847cd80d610f420b40e5820e04d470d84b30bee17d410387770ee617b42f185db070e0df41ba82ff002201b4035840f08221f64a4581bf01fa51d40d180e51da235446ab8d5318f2160c2d286fb06821f327cbc23d01353e4e30594bb0bda176c24294bd0c1a3e5a692c683071e34947c7c1d50bfd3d8e103838707060df41ba900504623e4a768cf8f046208cc7684ea980f6512a6bccd791ec538fe0e383110106512a70fc1af0f2a174a563c02507451e4e3b987710f25217e03393f52a651e4e38a87170a9a0bc49fb4207840e3db236bc0251c3d081e7d68e3f0bc6176c563879310be3f9c36b820727f2159a36bc7750ee21b5c71f8ea903de18347cd485f9f5a217c75482471f623e9c1508fa89f4f1ddc3ba87730ee21b4c2f986490c8e08a420e8ea9048e019c11187f3107e3e9c2034fb19f5a2b1c3c987d89f53019c71a485f9f5a0df41ba885f06061dcc3b8867f0e2a15341788e3f1d52091c7d48067044e1fcc41f840b1f4f116ca5d485f9f5a1e4c7d8885f1d521dd43b88fa71a4a07bc36b4fa78c163e9a42fce3f10be081a693c0671a4d3eb63048f7a9d3300949e44e418c0217fa693d0f1080d340e6d786151d31081e68182069a4b3aa43bb8771070e0dd4a71825c840f081c6c08d269a071ddc3ba87731a4a360437d8e411c8a188c6814d258ee636bc74c86231a4a1bf46804e998eea1dcc72ece990dfa38e272dc7730ee2388c72e86fd1cb53e36304860b1fb13bf69e183a09c7f54ec71f8ee386fa0dd477e8fd51ffe183c7718ffc9dfb0df41ba86090c163f647ed8ee385fa1e4a71fcfb72a761ddc3ba87730ee238fc3268647045217cc77186090c163f647c386d3004a0a847508fa69dc71dd43b88fd51f1a183c0128ffd0da60a847508fac9c7f54ec7db8ea9048e1ddc3b8841d088638fc7ea8ee30cb211ec00f805f1dfa00cc7d68fbf85f23b669f982269c7f1be43bb877506fa0dd43058ed9003e017c17f8fa705f2089c3f98827073e186c30b8e3e9f6f4f7ca9d8fb70c163efa70dc6831c3554f60ea9428aa771ddc3b884730cb154e60a981bc8fdf1fbc1125537a972206aa9ac551097554ce0338406aa6310342b3552f9196222aa96c45b080954ae44888d29f8f3f6c7e383d11ffd54a60358443082d549e42788d2aa4b017c111552380be0be473153df8c064f7aa90c2e30de9547e0e5887710ea1e4440580e906c205baa8ec5950636068aa8dc5890ad954661a881beaa2f013c1758186aa2b0d2c9ecc2e105893cd612393d89e673cd4799838aaa2710841d18409099615342635511854207d2a87c247054238d2a86c34705f950860149420aa1700bc74a55098cee0de43a45507863e09d41c55505804e3a527b4cf691ece0e2a353c67b0d4e1c6aa81c4d10d1d5406156828aa9df129c33b51bf89a246fa869c4250842434a1cec39d104620ec8048406a9cb150c0c154d387a64132a19c4a1078900ae0159432a9a350fc3a954b590761022a58c65d050e0342a35c61129a14e4e2a684b8873b53b41ce50f1a96a2102800c42107453a5e0148e958efe533441d94e8904320841464e93851e3a469e987829cc320841d141f183e2386630492709bf711aca5848c18e3a1c5418e874887df0c8c3a4429f85c61bca0f8ce931d2e2304341823100ce183c30481f126d210840128e611d86208c15083a30996534a0f8c6090c1e3a4c74b823111821a0c0ea8067158a4e4c0f883ef1c32421400b8ec31d22132c27891dd276e1f743ef93b31cc22204111868d0d1e091c35d862b03e60b7c10e8379050a0a7c6fd4e918462019c1d7841d1cc210243ee854d276e131c08291dc9c33183c3048fd31faa08c434180671d2a132c27884e323ba4edc3ee87df20024ecc44090f1044a088c346868f05e21aec38f871b0e2e15342b084bd29b61d7c2058e9101f206fc70c91629d2b0ebc260841d28d50fbe30786090462019c1f79085002e3b0c1508e9526a1534e72591dd1dd24d421f7c60f0c123f4c7ea83f107de5392a49c2af051d07c641c883d10824f5c9e9878b0446091c0f893509d273a5c4608609078e3a4c1e592a70462) (ReplayFast.packedGroup 6 0x22447f2555b8bd60e0436686f4aab30e041b982c4aaaf01c4075555590ea554e43285248fdb1db416d853d0fda1b8aaa8c5ef070a19daaa7c7910ef15536a6b82b4aa973d7c76584251ee1046e08d81829f2f0e141bd81cf03a63e5aaa4c58b1d7d4c0e2c7947aa35746ac8d984d3260546ae26884d52355519e11781da9f2754bc7c94f2580c6519a5fac1c703960714574804b17e93c2e01c80371e16040c79255478a86061aaa2c52d0b52174aaa1c05701fd13e617486a10ded13d627a84f9060d550621d8418aa7f08c474f8224aa770b0479b552f878e127c1e45507a7d2077aa71c31f0529537e33c8e40a9b70c9c13a823aa97b19fc38e54bb8832127420d548b8cf61cc438d548390060a32a40c5bf0ec951d62689450a8e30f9ca2e546d89a612e20bdc17b00a1513e0e681d102ad50ce30586131f3d50460e981d100a54ff69fe8ecaa7bb14649ee540d8a2e0aac9ee53fd80ba3bba9fcc1d3039a033a9fac1d3039a11d406753e783f201429f0c1ff0dad4f26878805b00c63bbc02f8ecb03a6073c1bd8385279208f4221809ca7bf3d5c1e98eb2a793074c0e681cf014610340674e9f80063a7c14653c78cee19729e0c1cd03a2041c0ab50f180ce3d7a802c8b70325400e2d9834103613ffe1bd837306053ff618a872a9ff30cc41b54fed87b60f4475c4f8789463e1a7f3c2e505ba07d2121c5f3063e0c8c327423f847e0de41214ef180661174778877e9fcb09cc24d866c9fc30b6c29e816d0f471e8c0744fdb815a0cf40d94fd985be52027ebc2db0dc13f562df81c09fa314fc1e34fc7896e4f9c1d04fb7a86250cc33b4fb188f6105a7d6c517096d3ea63d788289f4f12b407f4f9b85c207d27c9c3fd078d3e461aa85bf037d3e362c687469f0f09e406180fc9eff0f441cf4f7b8e321c7433d87489eef0d3c3b24f738cb23db63308f6384f619da7adc2e105853d2e2a894ca9e8316640d24f3784b207da22bd35107a64d2a229c4570bc2114a3cdc79b10513cce176821c9e5f05840234eff8aa23bfa796c5b509913c8e2b28fa09dff102ca0884ba9df30b8ca9086f70d963902778c83b294d3bb62de8ee38b7e1982768c27d06320c12766c4d70741396e70e83a29c53018c3c44e1da7ce12e270dc1d3039a0332709c7570da1384632d866127fa07ca704c5650831381621095329b5f0d1c2dc81bc8f1f00943c74da5864a51ea6d1c6590186196a6c3c06d0831361617186f69aeb18b46ba4d83820e1a042624d8185da1bda104c3dd1c860a941044d7f8b0e35eea0081909af305440c14d7584da19aa6acc43b082d355e19386450e8d35562a482ef030d35362a381589a0b15240c14cdf832a04aa45bcd4d02d5207e2a486f68fb32e1c679810f18111a5e34b85fe8f2715943418419000e131a3bbc44b07611dce2c58591098d1dc6050809d04fe03fa05ac0b52a0d17c605a94da881f02d466f43ab816a51b21c5c0b528e10e1e05a881e86fb02d4a274307816a17c2182c0b507150a7617c919485370c141b6830682430a741bb829a823f05dc6b640b5816a048437c811e86eb08c40ec420780c608c43c941218fb202d4a9d820702423f5c3058ff8824302d4a9d8207070e0df411e8375046204843058f8686eb1ddc3b8865b048e02d4a5d847b2a761dcc1be837504421fac3f88883116e0eac20e8d050c6a0bfc6ac86fb1aa50eae05a87730eee0df41ba83ab081e153438182ff1aae35526b9c42b177534966fa8bab021e30f2655cda31b4a1bec6ce4bcb90120a32466c02517960e823b9c7731fb654ec05a47738c163ffa2f1c5b30682520a2edc3410ea5037e26888cc816b32ac05a85e30bb6037c3b98d250ad11dce3b9877106fa0dd417e87189ae317ec17e871681bf037c7bf4d6f815e02b46934d6d81da014a522c2f11c690eae1d58a449acf0b6c29e86e31a0719b43bac8911155037e06f8e111eda18249fc8f7a81bf1be42f185db0ada037c7b686f906fa0dd41818d0281bf3db43ba877101be185474d4d6190c64ecc11286310e0534b6336838901d132ae7c98f6c8f27005c76145ed85560a2a05ac0b50bda32ac7f286091fc117b63bb87710cb6091c32c845b0be61e4c0338d2d083a17b469395331ace3d8c42081210f16089c1788d811b5e185c72d4d2d80ce1dc43bb865908b617cc32d82470f2634b469395331ec621043c582271ace3582696c7710eee196422d85f30cb6091c3c98f7f016a34b43028d79040e3dca696c77706fa0e1c103823d0eea1dcc7b98f411eee3db411887211a5935861788d811ac1359e05a8e049ac31dcc5228e6b0dfa35ea696cd7f0c2a360a3b3c76707c132fe01081dc8bdb02d410385ed0bc60e9c2274cab8ee217cc3ba86d0906700941cf47eda89a21d22f4d3d30515144603393c72799047ea9d8ee2816b02d41be8387040e08f205ad53b016903962fb85f527c102d605a85f327823e347ea40b58eee1dc432d85f32782081c08f80b50be64f04118860f1f2102d62f993c1048e02d42f487770ee2196423d845b1066145428b85111dfe018c01982230fda1e7c05b80e51956037a072c0e50eea1dc46558d850c2a384a655c341280623543ea81ae90671dc43bb86590be61dcc6b88d75106618ac6b0840d0e2a35bc37d8e289067081c08fc60f200502d63bb87710cb6)) (q (ReplayFast.packedGroup 6 0x7347be803d0c520744343818d1e920be46608bbd1c7a09041a085b31c6e126c585865b1116091ca5681b1035e018c09c8e34961709cc3354241839e312401e86290482354c31f86411c7638942c3831500f62bc2120c1cf189200f43148241062201e431e8e3b0b0e2bc63978aed98d6064230ac38106f60e141b983910726185245fcd9f1b4214f4353c273093622fa0c6c18d1e91092629e94b2831b3df40c6803d04922bb435382f90c020e44038837b070a08ec4e885fe95db00f476586a70f5301ac22184188d4f0be487894f68c8b4f4c14642499efa0be403b803d07020dec1c2837303a2090420e82491d96110c2258f5f1e9e15447b487a91e06008c3228295173e0a340878e608c8b073c1c0837b052a30c2124c1cf031a00f4300807912b625742ff42418452074c0e780a31d9601f403c8c46831b00f40e7838103a60dec1c283730cf219f47a48f690aa23d7c0c682290492028c120424988860906765822f1e7d06360e682f91ef200f40e8818d0832110c765952305420abc0ad8f20831b07340e8800700b6398c15082af02aa3c8203bcf7d00ee3d240e986a680ef0dec0e681cf1efa074c120824915da3a9401e81c3070a074460b8f4905f22c145918adb15e22d0c2d386450c7e15ec29b810f00ee2d1c249881b04765004038818c848309047be4aed8452073c7be803d0702074c1bd85e5070a0dcc12487451e7e08bc76580a308863d7c2a88f690f523d2414a86a785f22cd203bcb410e022d5201ecf7100ee0dec1c2823d0079092612486ff0df62d2a124cb490e022d72120c1d3168a059617c8f4881b321ac3e0403d81b201c401e81cf0492074c0e88ad516462cac57683330b4e15ec18681910f8252b40d7813b1651036601e8f7103a60dec2f785e5070a3b2c120823301b21154aa58b2481b3073c01e838506f609047b88ecb0466074c5918b2b01b21be4576830d0af609242d381d115aa0e041ff855710e21f2c0c7810b021e2c8459386a7053103660e9837b0bca1d1c7be86ff165900f67b881d303a200f40b28f5f0c6a01ac06c8ecb1d6610ac7a781a11ed6220e3058f568c6b107420c40d980d601b476580d91ddd059620e81d3039e0dec1c283ff29aa552a01ecf71007a01de1188f3e807b073412481d30bde179401e80771ebe11546b78b0b1ddd01de1c2837b047a073c12486351d96017c4418165044a30743f9807716fa3bbc0548784970701046a748838c6a3b2c4418b7d80da11ec9fc4883839e309c03b805f1dde02b405487cfa7e6549231ac1d3039e01ac04d41658492169c19983ff1ee23b2c02f81651dde06c43e7886d02ce4fec03681d3039a558a0b3c5790dfe155a0b2cecb00be09242d383ff1ee202b406e82230fe61fac9f288830c6a1bfc7be8ea50702070c1bd838506e61c7c2bc871b0aae19ec341867f10d63dd47b48f791032133428684b6807b073c1248f711d4a070c1bd838503a25364765824100be30845c88d631aa201dc2bd85a706660c3401e8f5f02ca1be46c385571dde21c443680db01ba1f2c721881b02ce063a0b2c37b0bca1d1c7be86ff1ac900f675281c31ade06c43e787d3295a50043c8818f007a123c34b8819044605943f580e9110609cc319403d880e349c41c884104ca220c3c48633007a126c0744b179d660f6c7b54b15849a349a585c06927f2116cab18d2689f30b6c29e948e849313e4124875713473de43048f6a89f33dec124c1cd1efa3dc427c82490c5a0dec1c289a30dfe08f464049a3839a3dc427c82490c5a0dec1c2823d18f113e60e68f7d0bca0dec3a3824917fe3a9466c8cc50af61c041868ce313460bdc27c46159ed215447af44f9839a074c58b849b04e607445c285eb03864ffc1b58c45031e043c66a8ca709f2185467049a383a207345c282d305b632ccaad8ce08d2f091c0e981cd08b62c52124c3850bde07342f2837b04921d1c7be86771986335c37f8cdc849307341248f7b0d2e194c32b8cd08d2f3dec12481cd0d2e322c3288c908d2f3dec1248bff039a0dec2f289a32aa21a5a4d1c757039a3a942f5838103a6070c1bd81d10e3e161c18a871b0cf61bcc5c1865119762df45858cd30662099416d836b1346327a5c1c3150b0e0e040e981cd03860dec0e88b8319862c4c66d833104ca0b6c1b58ca513473114ab34249849217bc1c2867713452c560699564934717941bd81cd0d2f33743a489a313421a5c65242498e3e1c6422d81cd0bd60e040e987571ef21c6c33d8f490de6092477780d30ca609647a29559055a32c2124c1cd17fe3a940e98b1504922c1466180b10ca6321258ac1d3039a2c4466b8653191d092618a8587070207340e1837b03a2168c1248b15091e55ac3298b77192614f440d9569190555ae18a8587070207340e1837b03a22e0c66d853d10363294ab4d4012acf0a64085818e962b074c0e68b010ca62c4a124c3150702074c0e681c306f6074419880b1162a2b4c16d8b030532042c3eb8c4504920daaab1c24701992ffe0e781cd17fe558c602556581623bbaab1c5e506f61d240e781cd129a252c34b8bf097ff07340e78bff17e617ac1c0871f0dfe3df438c87570e363de433d86f31eea300c352c6dd1ed51a5e3528696aac322b43724f7b86f617947bd555f8eae1bd22edc5b30bb5229645286e4aabb) (q (ReplayFast.packedGroup 6 0x2d54012819503ea07e40ee88cd0fbe2204346861b226906565aa9175054243c47248025158e0e8420e83cb1faa0ae416082bd020a504472381f3041e0c140ca823919be01240514e47820a17d42fb80110be6226402a8057010e03e440f817d026213b418387610da138f611882249b6338ec6d88d7916aa38f48ba8e490d6a0094723828b051a0a8419781f503ee07e412381dd119a1f843ee87df0f5a4ecc4408113022a1a3c34683150ed6186c8b784f900ce08ac1114e47804a201c3ff87ad104e4f5c7238113074207748b1815f079607e402b8f00a2eb45548b0c60b22b1445e0ee85e98bd21f7a878d4231051407e2c687409b6338ec0358d790da62d546ab84432a521ea471e8db11c9339248b4860922c53926307860b22f136c60128ea50ffe36c40128ea50ffe07cc0fb81f905be0af40ee88cd0fc21f7c41388811c921a3c34686510e3e186c3268efb1ffb08e411b83049b63009432b86551c9220a441287e311024edc34782291b6139262fb85f5074239240084fd59e02407c5c291629e03182c1e990209c9317cc25e86d91be20a841de8e488da71b4c78091329ef720a47bcc7e310123912780d139224e00942f98ef1105220943f1880927c62204895828d09721a3c0ee868d05e21bfc2a6871f0c3a1c6c8bd4ef1804a358a752d3d710f207740ef868f03f208a438f81f30caa1932751d3d7278621e40ee83a10c4e1a32369c6d322c2182c8ba46d3a24e38ec89780250be6183c305917922b238ac403889d051a0a2c34682f905421b6c8bd87570da53a6e3f088071c8b39140ee4e618c1644d272ec025096e059442993d72786077c3188ac69c57209c9f28e2a9c930a2c8aa4e47804a4f5c9e1949b197d39160fc8e3faa220a2a71ed1170c16446271dd1670c1645da5aacb55228538e61608c849c6f008c42e88291c5712dc1de83a087d70fac1e24e138b12164420c4db18e3e19326d0c06b08ce10dc20b4d9f8bee17d40084d9d8b120c1a6cdc8291ac535fe30e868c9af344a4306913483db20243c481ed051535be0ee8d65a7ae1ffc14641eba9d607ac1114d63a9da0e82284c1e70515141e28485df0a0d355e1ca86069aa70be46a7c2312a0e54fa682c2a10db61b52671c4d1227123063d4806b0be6230420c4ce188820c1a66ec56b0079336e2218606918311044604cd9830a0f1266bc27b04b93356a94860699a71f849db46358a9a18d2668c4730791331e08a93b7031208a40504cc5883a0f2ca664cc390b212e2104c2d1041109260e48248910714dc441478783921e1a353c1cb0d4d13e60e484f8997701947784cb1861a35fa2f1c1c50bc532ae2c28e3e8d5b072435642458eda0912483c2d1120d22fe0e588be8fdb07243f64ca7891655123d3c76d0f4d228618a88a08ae309cc2b84ca5803a519a444c76b11112d1634e8b44993f0bb459a4c938b0e3ff208dc5430235086630284ff28b9085e10c837f042d324629e8fd6991f041c2644c8b85c235e2642c67f281531e633f8e1290e7161c439486f8b0e21ba623c06d27e9309e1aa9480983b0d547ea4c178a8a360240fc2ef103d1dde301877697ff0bbc6824bbf8b2e355a5ccc5472a2d2e1600c83db07412df625180fc96bb0e3c7c74b558c16451a585c37106fe0b0a2b8c49b01ce0e24585456f8ae217542b74b4b858207da5a4c37706f24eb25a3c5390c421b8a5a2c32305d21d142ef86f6968716343a24b4184ea097259ac5410ded1c3e18e870f0e892ca6133866c964b09dc1a5948693f30dfc1bc8294920f0cfc298813f0d8a078c0b682b529ae1ed245fc30b04d6390a441c10f02de1384a2187b68f0f14f416d8f008e4b18dc2ff46a589362c2a34bc8c70e5d18562c3872e85ef1a0c2ff42f3912219aa120c5790e4d06361568a2c807b00f403b89a282cb1e1c25b40d380d6106203bc757297900f67be803d0bba0dcc59282f301a6059403b82f7048101de0698f7d0bd617741c0837b0bca0dcc3a28f7500ee3de43b286f31ed61b7472e8e9a82cb074c0e6800b133e27e448380cd0d4901de35a8f7506f617943a280d31efa2c9475285eb0702063430a807704ca1bdc0b281cd038607446608bbd1c7638f471c83410b661c94a0182db287d18560e681d30e963d2417c8cc10e0a2d1405688b90d2e3bbc41f8e2b08f63d7c878840a831b05946ce40d386f617940c6874501a506367be8615164a0bcc01e85dd06e6063417bd4df0ec90bce17b8b2881a73df40698f4905f20e040e9837b052e2cd2069cb251efa00f41798883117e034c7774b2982ca27aa45fcea50c5217ac1c086f702ca07340e181cf03a232145cc8c2d0b4e02bc2bd8d9b0ca222fa441c1cd07020dec0698eef015a3d2414b82f91931034e0e68f6b03a6034c24088828d4b02b477742f783a6073400481d51e8a03341268eee85e71a947ba8ea50bd60e0459486f704ca07340e181d116860bdc17986ff17d2338c75185a7015a2d040d84b4384ca07340e181d1198e2efc7248e470b4e02b419e81b10e4a2d0616d94a28d4b07347ba85eb07021d2c38085a50df632ac662833f015a06c43ea88d528061ad437986a4965b1a042644b2999561bfc6d846a58d4a3912593c47b08352c961238f7d164a3bbc0318f4905f2089c3f893d3051a3d22592c2591e8a18347b5424180ee) (ReplayFast.packedGroup 6 0x4cb266dc0211aa533560108e9a90ab0084a34411f8c16047a1e1c1f705be07ca08fc3c3076e3b7ca59811f0d0e336a08fc613087a02dc259937d265a11ec08f82591d3a4f3c141956887873c64343943519aa336c22d80d30b6a480c069854d006602dc28b84bb10aa4ed41e183cb000e4a9c7b583af1b42384c27b83069e334b5c05b8605254d22ce8f6860523a120ae076809a816f0edc45980b701a620ac011854d28da21740198e2890573c64415860b2362040c90b482b9e32001c05b841708b6034c2a683b71166145c019879f10554c6e8f6810324b93c6678c83b71166134c01280331c5238da78ccf191fcf182c0a64f1b8216042278cc025016e034c1db88b30a2e153401984bb1c5221725ddc1f52a1e07ca3bec1032321133e08191a2816f10741db88b300663f9c1e583cf07a60f341e8861307760ef45dd879f029a009420e8bbb08860ffc94b931b23d63c6c78c91bd0462018c3c4877f0efa528442e93b3016e12dc0d484cf103221ac2ab82f904494c6e7b5904d00c64c6aa4dc2b903ed4c6e003878529421f842a6841b08ee33840be805703f207723cfc3d124e102de3cf87b1016d4bb618686649fcf10741db88b3006654fc0128063299905369fc9202816f02dc79a814c970b4684081920491673b7ca5992ed2ad612cc21b8443000e11ec08f841b170a001c20d854d004a12cc20e860f0c163f9c98d83d3106620949f184bb0a2e22cc9fcc103233d22ce459925ea6374234459d51b1165396e2688e5aa5db3b7c21b94b32ad6001c23d841b0a9a4bb282fc3d120bd4bb6307860b25da4bcc98c953b1e6e546c90b82a12636145ca52411f81da10dc2208443000e11ec20d93f9277e2e147b1825904a63384a4d856b0cb2047c0bb87090a7e151402886b305ca0852ab4c1f303ee0b7c10e52e9a5e6080c9744edfaad252ca72ec4d11cb921ee0298051079607e436b46198462104643d86d710661864208487b8c3e185c9e5877190f618ca04cc007082e026425180ff0ee20de476f556d858207d204cc007013e02741928098aad7001ca598cdb1f6155a60038fb0aacf182c9a5556589ee559262dc02509a6316aa4dc40d2935458e3e6843d01a616d48b14f97800e3e5a45dc8091175458e2ac84bd22c60c1cab2c3f1075d558e00a83d31d99556e30592a6aab31f8c65f53a989ae4ea2aa8c60b2479552e3059202aa8b182c8cf553f8c1649c2976c6130c164bb27d4c02109ae044c7d48ac6970b001c5c2549b800e526a208c4111045526e076949b0b72033a843c029277a4fba5c2c5b90b6e03540678f631b451e6e13c8304808f478484384d3004a0814014816107b62e143cd8046a937001ca4d551b8c023db63ab8f6d2811336e21e8cdaa96b135401080d30a9a12e442987ab27ae331e0038cc699ab1f3466a548d970a00a4a46549b81da4efc067943f86a206f27f3c4d31cb53ebe23d8e5b800e106c20b854d083a396a42cc03710b23eb2778d4b5104538ee13f823c813351ec04c8e3a9dbf51ec04a8e3b8b1e034a6bcc17f0306151c02a41958136027c2cc947a823b0654a598d79023a45f40909159072a17cc1e383c9098a1324a978f930796132c27681270b6a0c1c0e98ef300a207e44664db1889a0c1a6abc5b52a3508e676f8e04823b50fc08e805b1aae449c7f3812129360de489982391b6207d47d7821c9b630a841608db11c760a2a11cc02504721ffc4298005096e44ac1458147223508e69e18ef0823b17dc2fa8011224e355ca1f80250242526c08e8239014210745638c5b105207e440481f505420a2c89554e9904e20fca748832a2e7209c6b1516da2e613448b65517863e08f2a83c297064204b2a75c2e90ded53660e781d30135535e1188ec2a9ab019c17c94bd100e0a32a5ec0370f0952ce730912ea9470c5c14b4ea3804a3a8aa4dcfe7052d523e173812ca90f065c096487b90f61f728bec105024106562f98195099645f4725943fa87e44e2a40c44d28cf065c050543f89a244caa08c3d3299920ae25d882b0785502e42083bb080d4fee15e93f584ae07da8bed11109ae44e28bdc31d05f945de1a1830499c310dc670516f88e20f228b1c06b086e105c251809d1b4a027a8a5c343229545761b6837906ee0b1c10e81f4a2b317cc8ac515b87da0f1a8accfd10989371e6e383b91b854536a0d82fd22970d140fb514184ae07dc891c34f0cc1444e2ea85d70a1543c62f085e70a153f563ab87149e0317cc32c86370e29391e1a886609b9f1b746e74c979b7a325c09d8b9c9aff372c64c813b173d34162dc81ba8da71b6477c86d087170e2c6518139174d186e17081828717051409f8b78832b1b4c0ca838b0c352d560e881cf02550e2e08285f31c960f24a9784c909da3f442da838b060e0744095461b9af2065436983950be6355c6828d7f1b6238ec30d8107191e13147e88b548c37009414582a103ea07e40ee88cd0fbe220430d9123298645e271dc025100e1ffc4138879158e0e8420e83cb0c360f1475291769b634564304915c8c37182430d868d22f935fe8a38609229934161e383cb1a0a00941d088cd105220940fc8809110207d4150828b22b635fc8ac4d058be6452c88991410046358c4148825101222041458d050d19337e13c80fe96ab162428541958da635e46d88d571c76))))) (q (q (q (ReplayFast.packedGroup 6 0x15342a892790eae384438e871504ae45eaad4d49b0842542c7199126ab4f5674ad2949aab475674a4d84212b4556962108618ab4700e430c926aab3f019c1ce559da9361084ace9271004a542cacf55a19c6644e2acfce332269567601c92b4aa170194a85559b8c1a4a02accc25d0cb9565e1a5825cab2b182495d5593a56a183493f55918c6a3a6aac7c02f1c52366aac6c4d3004645ca8a1c47b228548f6017923c8c6b001c41393e5158e18d425c54b38462562aa4dd585296649b4208c0392562001c304860d258e4a0411884112b1610ac89890b50902096474e80d1277e526c141821cab1700940178063000a1dfc9eb93b31c4152ce01c94b319a249aaa59ccd1296556260178e28a96700940038619083a105c23d94b30462018c01793baab0f001c20c841d0c31561696080392aa3334495a447588ea0f22a92ceed03795186a309194a9fb15a438e4fad9f5a181430192dca96b135425c5461820647e29b8c34703793db6a92929481bf145c06f4407a52a04148ca40398c1600e494b43c1a4de041c8fa43bba8123db433a9430807354fc1dd8603007242921ddc3bb2ab5026642388768073101cac3809926e20084ac183c1296a00e4459c60b25090f0604c88b326e20084ac184d519aa4f9425b83c129694dc62038fe6a68347dc08191929dbf4b3c0839206916722cc76f860526813b7e45983bb1dbd22ce45983bb0132008430593710462019c9d0cee71dd14c6e952810723f522ce203931b0776101c45981032aa122ce30588b2a6371814305931a9f5b4aac30092a8880f101c1dd860b254e3a9e30192d4880f182c203482da32604149414407ab0a00dcac4861328164a142039585006e04d4003951b296a005c85c904d226a096479b80ed277e03341a684830379101eac2845d00ca4e843438629006e181ca5a94fd105a20fc9f29461080e3eb41e58ea6a9fb08c43f087f3100e53f2ac4c021296b08c403393baa743182c1dd94b4a6e34e843029370aa9b553445e43bb8c160eec93843bf85f2089a1ddc3bb077e561e30593f9a596041c90153cf9d461ffa8b1d2bf020e47fa088c1c7039204421dfc60b077d413e85d904f1c6244da1dfc037004a0efcac28067277608c400287ab297a201c3f0810b294a135c2f693f9279e458aac2c0992b07182c9605573a3de54ec8de519daae604148ce43bf8c160efaac0d19b020a4afa1dfd40b0777182c01283bb09a60efc04c92c0877f019c1df43bb87763f9aabfd19b020647fa1ddc02501320eec30594a509a22164abec06725810eee01b80990c164b0403383baaaf74b3408291a0aaf349ccabbc60124e938ae96781071c5555d69668107240955ce8ce810722fd55c643084dcaadf4b0c30092c4aac7009400f90caa817467c08292caa7f353343c4940aa2030f44a6643bb804a1e2441488410842101c1dd8832a1d3181493450a58c164b526b9d2690c0649ca04cd53f21d202646b9810727f135ce6b99295013343a404c9101020e429400e805f045e546c750803905423b0c8fb51019ae6440400e805f045e546c75082a11d8600e49415525820e47e2874c037013243a4a8dc01d045e017c9dd51019ae60264880519da33a040c900550f8b7a06f2a5ad2a70c0a4b5aa52d2d70c024b5203ac02509ae045403a83a2a203182c88053f98c1648ba6b9cd731e494ede11793b69c6f134c1dfc3bf0f1238da9c9c4d11f593f1e8d18601234135ce6b9953e877f0f041df8fc6a47b018c91e535d84b23842988c05118e6015a8f8c4d309a247c292ec4d309a247b292dc2810ced48f600394f50f12107442e93930831462609a81089ae702646b99105803a43a630590b8a13f52bc4644e2ba40a18049034d738c1602646b981031c56480c85c805f297938ae30586130fe61f8494290b9045e329467f95249ae7182c30786130132458c6b9928525b242e4160822f00be3b0a6b9c09927ca182c6b98e2b00be1e14a5e83c124ba53248c44e2ba13e441485484d51f5935ce30586050c0238ac02f8785297a0f048c4925b1ae648f2715c60b213e43a42698e2aa2c71f848b1909f19aa43528b1c22f03bd3d0e2158f7e8f3f134471540b789a638da04cc79f0c0a180c21e8f971e86029405b810522c6026205bc0b7276946ce9348021232d1e7e305879e9e870edcab5479fa54e1e7c792c60b252d205e305935c8f3f3c941db956b262204148d988170f3e008c08291908f3f041440b80331c5220a48c884d70f3e0e8240bc033004a4fe40318e290f0a4eec41487e1100e08b411581dd051a0a2c168832f0c26182c8c98f431e8e558c40b53f9804a4cee0198f191d3546ce98881051e4a46cc93a8f25268204140198f2500c61e1466a860b23d94c4605b933b016e4c4299dc02527f23a6c3058613267550d674885eca7f300cc78c53418c26182c9a051b3804a008c8d953cf883a331a792cf252a7d421e00b90869e4b182c1db8f2529664a5c23d80b70c02001c20d92a72596159496d80251aa64b52792cf252a7d4c4630593109e4b02dc7928105276b182c9654f258c164a9c30580251e4a4a5a9bec2310fc21fcc710ce2127953c963058613006655149428cd51e33018c3c2411f8fe63c9205bc60b023e3c6405b8605087a4b5ca5a9270816f02dcaad4f198c164fe276fc6130c16) (ReplayFast.packedGroup 6 0x134c011957724e645141e4845b00e9444600283c0a09f3e4436c4f29908e1eea6d8cdb116951fd69f987f4889b0b0422683c69b630b041e384712a3211360fa8b9902b5051e01184d31b3500160a380050072113493547ab85563a4a226c005089a019c8a2444d889a1eac1558023006a50da303c0190c0d11362268147828e04140029190889b001401c926b000a499422680052af21eac00285f30d0e135c6d8828b05420abc0fa9277078e305c36a4db18046331e4048d9a8f570014933444d889a019c0118421296d181e1ed802929991136002926d19a20014303444588b63ca20a3c005028e49ba203c4451b610a9e3af8716847333549be42238462088a03ace05278a4002002c03900ea4a44002806300ce04f689584752525001601c814700ea4a442038239000a00bc08ece332255001626b80250f0a00149dd94f50fc21eac20e8115198e020c8574075847204740128147027a00d42f688070f5a209c3c2860d00c601d4abe413d8472047409e8063054e44a4033847525010a9e0a38239023a04f403180251d361eb44138075054e135c6b142a780ce560209ec2392b4e0474153802f247a041409e8e33225104f6014802f004a3a6c3d688272222135c08a8113158e0e8409e841d07963a841e282290106113482751119c66444291ec239054e00bc08e81471d4b38cc89942a7804a051c3c2800527761f84403889d1d361eac0ee828d0516530c416826906160a9c26b8ea302261a3c346876b09f1047691e80251d4a04749c1c03528693a96343803900be019c859956b256104760128039023a041493f91991d36135c95a87ad1d4a1e1208ec147023948f60128039005e018c3c288071d3617b493f4ea5a79e48f2226c41d004a135c0898115247a04f43ff8ea127ae3a8c7528083089943569c5860d2661047601c92b280eb1a1c1ff847521aa01d408e53058fc251a266ac42129d111fe3c28cd488db11fc2368306a29f11fc1e4423984721044982803922e20aac9c18421229e183489a828b100e209c41983cb1e114e0e306803922e2334496051718c1a4ad28b3c60d2595104630692968473104411c92890c024a14ad29286847310448b39171020a08e49d0956f2af656849c1557b8822569411c556f804a00bc032914f0f0a33548a153a1ab4a3f1a11cc14722ce4a5ca0594a519aa1084413883f047220ca8b8c411028e04d49658109259e042c30095a52af5459e01c959f2b4a4ad28a7c0250842542a2b2ccd125011046ac2856519a21044ab750d5ab0211d489981052221159601281470072567c94892b32562561c2b28d532579424611893a0828f051cad14e5b8c1a49c20a3ce5b00ce051a226d0d5198e46f20a3d167006a42448b8844d007256bc0a393231c66453a0a3c4d1004a3a8c3ff8853028e0012ad7c44d250945c68b895a3889a4d4693893338c1a49928b8ce5b00ca00bc8b3c44d007200943c48785000a201c84884d11b363a8c9a885ed2665424622691670c02291496b444d9cb6019c226917100724242ac7c58d0ad145c6017958f2b4613448b88019089a459c72d9271207e182493b915b2b5e12e442b883b275d56c6123865cab5f3cfc2a685511e0249e2ad1c44d2aee459aac7c44d0c0f00e4935444d9cb6019c259813502120094ad186071b361f8c4048e450792396cac78029005e459c8218f49225611b423f839d084642bc8ad844d060d181ead1958f00724ad43039290ab5708bc85946078c0e568c0128e9b1d464f943ff8147896e051c145558f804a00e43c487851b361f844038e452521181e72d80672b1e181cad09166ab47396c03395a2889b001c0768197089a0272ad1d5a309a2459cad595a18c025682ad5c4d12b1f459c300929b004a4e1e01793858f0a3a6a303c6070072567a8bad58d19a93bc677883a2a2cf459c012860724e5459e8b391750c0e4e0e7199136a60b1834a52523d822604f41455175a2ce396c032802f0f12366c26887850c0e529493992990c1a3a6c94351718f12366a8b6c47d0791459e303915180724ada7d7cc6b10e5396e72d8faf004a4516668926c9e0317cc3ab8f010e2a11f42358737060d3ebe72d8faf19a245447199144a2a3396c7d78cd11c66181c259917122ae18048b68d9b0fc620240ee828b0bda07e415081f522a105ee108817a9f5f396c7d7958f0c0e1344ab75143a536180494c4faf99a2396e3038039247a396c012801f260a4c2c86486012ad5396e91e8e5b00724ac272dd5a30c0e3ebc30091671cb645d4ad186071f5e18048b38e5b0072450c01c86350fc2201c44e95910d1a07742f6861d26653ebe01c8faf22c948f691e8039004a49aa91ec02f0c0e00e491e9385260a18040319387270600142688ea2a47b48f4ad1c60700721344acfd2b70c024ae2848d1271c6649aa08ec11d212145d623d9174a2cf00e47d79166823f1e1408f549ba5261084acf4607a936181c933549ba9365694ad186072b53334494955a38c0e567601c9290a937181c94b4a458c1a4a22303d5a30c520e54ace860729361084ad395a9003240fc306926500ce3cfc1ff84b3026a17cc304927722b638ccad584091f4620f49e983c92a5e11f40dd83072b5e49e43ab8c850e6638441508717048e2912ad7c6f905f215bc14d828f2b5b051466055ab8be6)) (q (ReplayFast.packedGroup 6 0x233410093f8904318648ce8821244218349fc48218c32047492a800d001e0394a6f925709ae413a3b8c85b0a4d18660068005001e17fc33c867f01ca1dc408183c7027a0f2c410861907964b9426888cd04024b6a410d193251220949464771a416186666886192afe133c0f6c55109a20be49ed40e5800a003c00683c7079603942ff867f0cf246749698edf09ae0e8417c882081cb03941e48771000a003c00685ff0cfe19e423981ec904b134c0a383a11012209414693e3110251b437f950283db040c1ca85070ade040c0f686190206466c267855109a20a6c71641eda34e4b240a3806703d948f62a88067298e51b28b1c067081503963b880e50c1a494a888c00f001a50a2072c0e522221dc23fac03105f2018c3fa51118c1a498430c814c99bb0dcc2f2837b0602337277ec3cb1df91dc6072844d25064d049468619828e2024a4e444d827a47d2222c55108b6532a11cc27f2a2d07ae3b881da827b040c226411d99a2186408e9293238207ac93d411d888a186409e811d004a00148b18239222148de1578074a22308c46a98ee905564a32222c619023a001411c80251aa647049644239801e003417b411d8472458c22292bf222204722f4c5e9197d111609e91630c3208e40128005001e003422282311aa63ba49cf82af28524e72222c239027a1864012923720c6210441481eb088948de8e08618a2c708e48b1813d0c32019c42a8cd50fc108e609e84d30472526a831c7e310a904f6831923724f6418c30c8025046207ac088813ca46f418ca308619238252cc09e5235805e3a44a6150638472418c6689580a0c708e4831511188421864012950aa0c718640f591c110591af69698105234d10169688105234908e635e8611080a08e46689062880b0034002800f0bfe1af433d840519a2182496044058c3210148e0928c899f133c90346bd8d7a48dc88886bd246a48de66892c6a46b0034002800f0bfe1014973867b0471418e94092c509a2418a35ec619001a001400785ff0cfe009435e81eb19a248d235ec61904620034002800f0bfe19e433f8025047248d435e86350fc2077a35ec00d000a003c2ff867909a24a2423a86bd19c6562c90352359aa64b2211cc6190842019c11c839d09a24a22202c551080947060338238a2871204898411180c60442888c61903d708c4012842100ce07ac74a50638c320094827cf791b3510162108619004a0f2422d840510724f0ca76839e8d7b040c35e4fc7a95e235a7d1d25f020647ba751d1c10206489274bd2090206469230cccd10c31388e17c906298df4a145dec6092515208e00c948c8c331864411877c8c33396c30c8005001e0034936842124ca3a5c719912700ca00bc1ce8e9509a20e6c5de81f118dd2ef693384b324f215bc14d855105f23a8c7d18bbb1c4604fc0278bbc9d2f40fc03380191d2d3db6a0181b31e8f1e5446b4f2f806238a2751c55105f20a3c403883f2a5a0f22637d4290bfe19ec98f477d8efa47d2411c6190792116c240926d084231bc411883b294e449a715c2f9251938163688db1869e0b0a30cd26f020a18648c84cb180523cba5c2c48104b21972222d3371c0a108422246bd8d7a36c41e4444d889a2d2c35e83c90b7a546230cccd10c311ebe30492c68c33008c936842100ce52da072c00d000a003ca144075a4120aac9454005807201d4072800502064662002c039000a01d48fe4115822a040c08391da822b490c082918481cb01d4002803901ca134c08a959f25224ad49358ea30ffe0a2c14682a105f24af46429594822b00e403a92b50072001403a80e509a6045442a86190fc2108408fc6352561045601c807524d503968fe8107256501d6002807528c201d494b80752b521ebc03a80051eda134c08580e5170a450c08a958d0402227493d94511c66047c94e4b858f5e01d40028f6d09a60394918860125363a8cac68853113a51b4a28868d0aa248d436d8c79246d1ebe03a95a900ce01d40028f6d0842134c1ce46bd879211340658b4a823f17cc22682c1209d0456072802503ba1f8c0a341118062047a072d26700eb00140038075233a0444072877d004a04548cf87af1f8d045603a8111000e03948cf807502221df400281148223001403a919d0222009435e8b850c02053490387af89a2366c3f18f7903ba08049a046bd800a01d40a68111000a01d408ac61908423344abf4111800a47d203ac005004601d435e84d3028e56348ba87af0fc6202444e8111022a044c65f81df051a0a2c18682d304d20cbc7158855294a1a3434793b70eda32c4a314e2b913a080410293051e8e1e1c943868d0c024a2235ec075000a1af426b93f91d461ffc1468e2b020e0be4969860d0c124a0c71c92d09c57001403a86bd09ae4fe475187ff051a0a2c15082f92416182464292088d7b00149fc86bd2aea180471546bd80ea001466895a522c501d688884d3028e5634404889d247a0a2c34682a10db61af4888923d2b1a2274a3a802309a6051c404828b051a1a3400295030f5e045408982db065e01d417c860d2a9a21ca35ed3a10d7a4b6203ad11109a6008c1e4845b00ea4f14888958d113a134c91e868d0db6051c404828b05420f249d093bb25b14f16888958d113a134c91e868d028e202435e828aa77751d423992c6a74317cc36a523da222) (q (ReplayFast.packedGroup 6 0x55f6076957caaff014416f87b2aafb0d3479381b8aaf700bc0a45579872e543aa5bc1f305853fd62eb81bc9f8312bca5b4f1d829e0042789c14f1af13c367868fb91e26135c7fa4f0d9e3a3c3426a8fc09e3b13442698f1c9f6700e40028fb2aaef1524a9047b3864a0c1413e87b2aadf0c6ca0d47b384fe01420a4c7b3029152ce27594b2a8cf01aca6c830719c2519a8bbc2dd22ed55ae398948b0e2e16dc2c48568aaa304ac09785950345325e1c58c96aa9b16242db8306aa5b049c0c1550fa55e4a942a892a2a67b49e4937855124d94cbea0c851726194cae941928d0aa24a028dfc58b081a15b28ddd2730e4249d28dad1bb26564cbc26a91b4a3774cf48df91baa67b135c269933caa170334a81d50f01a1203640688d6a9db16640d154cb824651eaa63c5bd018206eaa60c7fd11ad52de14380fca96719f426354a5869609ec182549d8a8a1bbaa4dc67b0d621aa42a282e90de952363258647064e164c3a2547798f2361464254758d520c8c14a546d865251eaa34c06108461022a31c1970b395186376854902b2055ca1ac34d05894fcea5d949908354f762a482ef0de94f3e5058a13077228629e2c23513a54eee1509116a73f10f41d8539d83aa00429c1c60d0c2655427a1c01f1e85220e2c088828d4f1dbc35345e38ed2178a9adc1d517cd0bde1c882f6a6af0e44a144cb1802a32c2450c76b114131be3008c6ea66f018c9c15325871e4ee280ad00f0c1a405298fc24d1c694c16834860d21094956ac787169f6f0a147db523d8cf618045ae51718bae15a2853c31905f9400639887149fcf4c24304930c9d2701b412c847b2a4a035270ec38f002122ee45d8702828f07541c894c0816f02dc3cf8147016e46225e5c7310c9d216630592d88f3f182c30792d8816f0014007800d285202da31ad2bd023f182c96d40b7823e182c05b92da823f051c95e80b7816e00940a3926b0c16009493840b7828e02dc06fcf25252102de08f82f901be2f2c05b411f85f2037c0a3926b09a6051c14693db100e154408f4255857a09540fb4149838a07240a442218aa2387206fc22101be3f9a288c2310a21037e1108635006e0014007800d000e183c2ff929d0cf24a6c9c980df10ba1074ac487892256019c7d892928c6b0be4110860b000a003c006860f0bfe18d430984d10f3e21644038063051e0a849428f37226918d631a867925b118d63098517000e4a2431a93e5297a12ec03180670a9a44e459392c48c6b1fcc403828f054207dc79b82472272018c1134221828e088493545118aa210842884221828e4a4417c90010c6a4adc118917124fe429c95d94930ffe200c9eb93b303b633fc1104635828e4a4431a927f214e462231ac14725220be4800800f001a3a4c155861125620a3c95d94df100e18d495c5189a57642a630492b4a003466408191fc9c3b387480050a7828e0014007800d17ce4ae42688f79214e217425c85512561429e26895908c6b134431a4fa3a9721cba202c6c70d8210141474f2f855e4f72751c47b01a93a4685383d12151051e2598146888b13442224cc7850603fa0a3c14701ca3a447198cc722553a460129266998f331cac488290efa003c006929725361824a6f929c998f047494c4809895a0ff20a3c0e5198e0f242398809028e48ac992813d26b618249ab414780460f240a3847309023cbc8ab4809a52e0f2422d8005001e0034304880928524a72663c0e528c1202691e929e880b22ec38240e5880a042c8c480e48a13135ca2840e581ca14249fc860925a11af6221864e880b142407284050c12502a284ccc70d7a039474881470fc620242848cbe9d23184493b4e2d85be0b12663c6bd0c221af475180351d220094072800519a24b1c0338e930f1238b46634ea38d7a184435e80e503c23a8c7d14e918d7a184435e80e50c1a4c626b1c05700a60a0c10a4cc7a5c631bc97346bd8d7a03940028d6324ca4a2c1578519198e4a24637928d1d761592663c02509a2331ca614d638d7a03948d380e519a2413c0128d63001a001400785ff004a495433d8e33260a4b2489882f9005e018c7489492a60b14641578ebb24c3182496d5255a09e45d630492d69ac700149718c6f25ce38cc89d802f00c633446b192c698df003c00694768d7b1af40728c6f22ea469e70c9276a09f0094268904ea33b1c5438d911186920bf287cc7310d613c6e2f58f92977b2ef4942861125b12ef63068bbc9d4718343048ea29d2f182496f46bd81ca05343048e9681cb039409a8f1b0d793a4e03382f90f5535be1458809028d233628186b0905b017c87c46bd99a2233435e802524dd1af6466800522221af4ac080e505f2019c3d5882d177607e46b7926e99c7106401e843f060d1eae01a87aa919b2334012800319a20034002800f0bfe19e4671800d000a003c2ff867f24f20f2422d8f4b24d9338e2689274919b039466888cd001a001400785ff0cf219fc749802f1c6644f48988ce30889450e033806322613b7e962806522713a4e74987891c5a4b92222c44507913a4e6b18789258a38b62688d9a9ac71544412c78910492336033806322860f22412c841275d2086211822f0a211df62688d628c33019c17c8e9281cb039401280230ef9039641083c7079604f430c80e5023a003c0069575233a4a0ca6f92cf09ae) (ReplayFast.packedGroup 6 0x39e42ec85b90b7a03f45b98b6d078a022c03583b916d610047e4408d838e0724043891303962b440e28b5f122a02e4793808c822f0ee47aa408d838e072404381c516be0d340de81c7039207145af81cb15a2030405f8ee2810f02341a68087022e06740038153037a06e42ea85bd03460ddc16181c300a207bc06841c3811a06741a68153037a16f42df81b9017e19820cec087011a0d340e1819d05ba0c84182879b01e206fc2ea81a28f37045c04683210392072cab7834d03860b7418289190f6622620cec1170392072c56c879b033a0c6c476479b833a0c6c1bc879b022e021c046834d0392072c4958b25124524ae08b8087262123b63cd8117011a072405f80b911d9248e44c891f81fa17640df419d822e021c0ce491984ee01420ced551033923b647189191256004244ccad715aa087c56d479b822e021c046834d03860c943d9837f0475067e10583dd115d045e04680870f360d341708151082a045c0e581b9037a17540cf8123113203144768010913302341a681512a491e6e0a882e1069a01240dc82b7817e52da043c08d069a021c1708151082a0adc07681b8882b075416142b7811a021c0a8834d037a0234043811702a20d340e585d70c36048c0dc88ed2771045e0a8834d022e3fd46454087811a0d340e481cb010e03b403488db00a223640088153037a16f444c93be810f02341a681c903861e6c049808701ee0254ab782b7060a0ca40dc81bf02a6367c2dc85bd11c6105448f957d273a2474acb8922923f0724499893f123e251c49b864f0c6210047f142b7811a1e6cab78087012603dc1a681c90372054c15b959711c62464abe892b923a248e10f89209233247c10f892291c724ac49680108f3702341a681c90386072cabf805115aa0b7c5928ad7043e2b6c1be8f91037e0a1432fc5bd0cbd1ace1a5879a8c9b12a422843b384fe08ea0cdc4b50aa906561cb8fb8811b072c0e2808d032a066c1d9864d11c603b40668aff048e09d419286b291c706540cd83b30c9a0b840e2819d033e0c942ef897b12fa567a326c1c5022e2c0c471832504fe024c11d43b3833602340e481cb038a2b4c5ba809301e2075a0cdc195011a07240e581c50452066c19083b3122e246456980ed27aa06721d9c3210246532c0ce85991c61066e0ca808d0392072c0e2819b01da2b4c06688e305c2053c08b88991af1066e0ca808d07660b844cc819f0346045c0b8812511c603cc025864d0336051c1b682c291c7072c0e288e293330ecc0ca85950b32266408b81990c9a563a4ccc5990b2a177c1d982e1032a072c0e28183029e1934471c8e111c60042326c1c500960ebc580864d13020e5c4c88993002126064cc8997002119364c6898f00210ece0e481c516f1065604681c90386072c0e2800700d206541d98ad301e202ec5bb821f16f60c6c8bb951c87670654046806d00d2071417083b301e203cc05d804b06fa066c3268b05033e16541d7898116020e5c65b821f190d2c160e28195011a0ecc05d82e101e20df4034806d01e6012c0cd864d024604941d7898116020e5c64d4b019da608bc7c14981997a087c646464d9912087c65c43b3811a01a4ac783210c99065604680690392072c0e2819515a62bfc192958e832b023403480f1032a075e192823a832b0234079806d00d207240e28b75009606540cdc599033e114409283b2832b0714046806d00d231f47648f5d084610947a68b2f1edd02360e282a12b1202340ca80490096066c0b88123024a260402d808703ae31ec63f8b01075e31f41cb8ed31dee3cac7c1801d2af52c0625494ed06f203f20ebc1c51e7a08bc7628ec718ea075cabd4981ab12066c09181c5130a0714ac4819b022e048c4c18010833756240ca8049011a0b840e28b01010e03dc1be819b13020db4a3d85df0306053c4c5821f160725ec4be8010931726244c580109303091c170837d0386071418283211302087c64c498185c207144bd897d0022053ca5b419b832a2c0407b80872b121acc19081951602562404380f703361ace17081c3038a51ec18285df0696060c4c0897f1e39066eac481951602025407b8087009607141b683290336320c170825d03aa1acc2a18183029e367c00883b10726140a359c3c7038a0ebc3598b031e1a3282581c1d505c20e4c581939d097e3ecc2ff46b38d662ffc0a78d9f273a17e43584b03898613043408e26960306740cf83790bc203f20cac1cb038a06545808b0d03392c06ac481230c9b07140e58b02832b072c0e288e311c256243268b09011e56440e581c50c9a2c240478599011a2bfc471958905c20654a3e836d06f22c1410f8b01164a0974789939c8c9b072c0e2864d2ade2c12326c08d083a027c00381cb038a5624ac681c503962bfc10f8b0105c21934586c321160519360e281cb161e107457f81c3294a51ec58985950b1e166c3178b0d09862c4432684b51fdd0236ac482e103960714192958b11c2238cac7808d2b2a177c0cb959f9e3a060aacac1cb038a238c470947b2b23045c008558f839607140ce958d82462c0aac4c1c90396071456995892b170c9404995850bc2068aac4c1cb038a072456981c316ea55bc5bd821f16ee0d2c13c9589060a0c845bc5589838a072416e8b78ab0f0c6c17e55858126343aa8ec19d2a3a04baa76c09529d9)))) (q (q (ReplayFast.packedGroup 6 0x1e6e3068fea873f074c0e7837b070a08f411d87e7109a1e6c1c68603013a00241cf484d83a6073c003809c8f371f9c1c2837b0476074c0e7879b013a0024005839f873e17fa3cdcf6b070a0dec7a785f3047a18040e781d10f36132c0968f7509ae13442628f148f37074c0e882291e9e3cfc42680531e361e6a426c5eb03a617bc0e883cb07fa4f9c3c7479b8bd6074c2f781d107e6014c9ef878f040a1e6a41cc5dd0bca15a40f247fd852e2d5225fc5dd0bca15b425f47e78c860e141bd823d0476112c7a747b38cfe3f523cdc60b1d711b5e0228ae28c8702441c2837b047512fe7ff803c83b7018c77740e58032008c75840918122039420e837b070a08f422186430dad03961ca8229083a17742f785e507fe113c22886290c86190404881db01ca12fc7c2879b1de6121422e95b11a4d1e6e0e981cd0fcd12fe072807103a6073425f87b30f361f9e12c80cc8f3717bc1ca85eb07ea0ffc2ee81d3039a121432e82470f36263c47b8a7114ca02bc2b8479b9fda349c77d845d1fa512fe7c783ff073d00b60169410873f17742f281e51b4e17742f2856883cb0dec1b987e481cb07541c78b5d002202dc0f280e51f5507961bd8373097d076e2f285ef072a0ffc2278641045210741b9879b1682197422d81db1f022c5477941db84520094693953310724f5c9e181db073e187c0f28f9e8f3717942f7839507fe114404881d3039a033c20e85ef0bca0e541ff8451012208a422d8e1b048e349a36bc2291f121ecc7c4837b06e61e6c0ea86d7071e2d7400880b71fba12fe25f87e585fa00f236bcebd1f960f4c36b82051fbd1ece0e981d110f51e6e75e8f891f324f841ed8fde8ecf20fc9d7465f89f6509ca38830689f713dc27d83068b9f166c0d245c58a8250aa231c6f507bb1504262439b8e863e34a59874686070c7418143638a861312165c5432a59082e7f983f283870a0c080419d85f2499a0a7c34d02b206ea0a4c311061a354208dc1590379046636a876481e31c2c61340c58b561bf43a8947f0e5502f628194cf0a0902ee29c80430c4e1d9c07440b9a5624acc046c551257902262008577103621b42ab408781120b8405d834d02a20b0c04480bb02a20d3404682e1010e012415b4087811202ec0a882e10396071c043834d082a023405e80b90022046c57b80c51af204140de8af90b722bec25a8f64818b022405d8151069a023405c81ef2a0502e60f08089017605441a6808d014a0b8404385d106ce0d642e281c70396031406380b915de52dc57a8af9009e2bcc1dc8463049e1ff442840bd91be012405f81f2817702340448087038e072c0e28ae9129a252c02480bd0176004474e80f0822f0ee41f040f1829e0d2c7ad40bd838e021c0e2808903962ba40248beb011a03cc07880ed12962fd44a685d10b9e0d9c1b185c500762fbc0ce8c01023221340e181490d6a082c0f9811717f202f4008814f0591082e4a5894d014a0b841f0883707ba082c0f0846317f202f4008814f05960db41a183b317e6087c5f6420d8772118a0a4c119118623440e281c7010e00ec044808d17ea072c57480ed01e601245f5819d1802252c4a682e10ba2173c2e5836706c60d7c1ac85c5054208345fc80bd0022053c08d8bfb0cbe0f8c1f08395016e0e5c1cd8bf70f3607cc0a4479b97fe186c60185df08b218a431e8c050d121cba0a4c10b020a3c2c76d8f3100be052232fc14f05c220dc1ee820b03c2500c6d88c06841b04644268087038e0714044808d17ea02942e885c50cbd04660e281c7010e00ec044808d17ea072c57480f300922fac0ce8c0101e217442e78363289a20c408c8bf90f36083460386b50d9a300c31386e282331f940e381c5129625340e58ae906ce0d8c05e8011029e070c105811903c21ad416441c39296253431381c2823351340e381c5129625342e783630dc6300c5ff811917e11e6e4188087038e071404481cb15d201245f5808d17ea02942e885cf06b2171401d820d0d6a500c469884f0cbf045c231420d822e0f843139577180506760e381c517de0d9c1b186250f360794105408d8112021c0e381cb038a00ec046819d15d22fd40248fc117d63004312865f17f22df47c3827f17de2fb4106879b8fca223c737420d86ce0d8c105820d049a08bc762465f8c4a07140e385d10b9e39bc44a881107c2045e1dc8bfc81f319b407bd52b0ea502360448117011a0d340a885bd038102360448087038e072c0e28ae9129a2fd44a5804901f203dc5f5808d0c4a189c60081c3980619dc2a48ef8811b071c04381c50112072c574804917d603dc5fa808d0076070c0e381c517d617442e7836706c6082c3f38811077a0f820e1c1e12b2e07945f74117822e02360e381c5010e02240468bfc822f0f240448087038e07140ce8bf5022e2fe20cec089011b0d340a881b88113021c0e481c7038a2d7c1a6808d0372021c04681c7039207145af834d1226072c568891502a600440ce8b6104fe022448f419d8392071c04381c516be02340e58ad1033a12b40e18fc101fa09e45b1821f16ce39e42df865e8387071c0e481cb010e2b444898915038a2d7c0a9808d00220d34045806b037e2dac2dc85bd16e62db42008f5c833b07240e38087122624540e28b5f02a602345b8801103962b445b4805705062c945b1821f16ce) (q (ReplayFast.packedGroup 6 0x297c53085fe8bcb36842ae81e48bbb17cc0e88c8e807b00f435944fb807a13ea27ac03d294912fe01e865e897700f49f9446d807a5532207c03d22ed101e01e8406875700f4236439f807a3c021c3c03d19c10e1601e8ffc870300f427a437b807a3b4205ac03d01690dce01e85f0860f00f42074305807a0eaa180c03d29310a6601e838683cb00f418341d3807a0c120e8c03d079216d4a9784c522b236720e7c2c103ea1b54176869f166907360368b26826f1da419d8ef4821b055c170818681530e34302935a8123201ca49403d934602442f585dd03a6073c2f2810d0c0a00f49e48137015212ec01c94770ada1e346688ed71f4a3e147878923113102a609b803d012204342f981d303a202a402983a9098904de048810d0c0a17aca3b888e807b0dec2f28091021a180c302874906e600f43d98300815302a4048810d07020e1410e8e9d073e18142f586f70be604dc9e486d505421e14403828b1e9102a608680910bd60e0430286f70be602a41b982c30da9043608681cd286621420e6c373097e02a41c0810d05863212086c091071a075408681a18d0217fa09bc1d3026e02440e7878d0532112c7cb81370122073c0e9878d05320e342ee85e503a207340d08053074a51e40f241cd81220e040e7837b03a21f920d0c1a11d6a008475841a187020dec1c28373002e005478341378122074c0e881a1003a005c77081371d550686048838103a60dec1c2837303a250b47c580131d6a04de0d0860b109902460e981d10c0e3acc0298f4f012204dc2f784431d96007c43d8643188e3bbc01781cd1989181e7a7887b026e10740e686068bdf024409b8f4f0bde17943d584588c0f181c7b54643839a3d3c09b841d10f63d5c01b86431d96007c8808f6a8c8724b404841cd8122016c9e481cd164e4ff20e6c05b026e237c7a7409181223c0c0e68eb31e9e04dc321841d10f605847d48f3e8c8712fc7ba85ef0bca04dc7a7864308a2245448f891881233d3c0e68091004a006475a4091839a17942f7813708a23d3c0488069073e07440e78007025a132c02d841d29e90e7e49f887a839b04dc7a785e50bde11441c081cf06f607440488007107207345aa812d09e60a5a0e6c5e50bde04dc2288f4f0122074c0e8805307960144034805b03f23d3c09b841d10f63cfc0128833299a20a401787e3197e3baa09bcf4f026e009400f81cd1d9e0a660e981cf0f35073609b801f004a1dec7674137873e073414c81370ffa1e4c265805d10f600bc3c4882903a607441d083cb00a62c5a3fec13710f60e7c01781cd00ba0e041bd838506e63da44a687fd0a9a07924a6c87b0a2e21466688f568ffb0dcc1bd8381070a52847b4439f839a0a6409b887b07020dec1c283731dde01b46238d8700be38247ab854d1ed2145c01b94a0839b3b2c3d5813783a6073c09b879b1d9504de3fe887b06f60dcc1cf81cd12fa253409b878910823d7c42893cc92fb108c7af47fd80c23d7a0e6c1cd0ff925360e781d116d6074c0e88b9100f22b7a0e6c1d3039a073c4a68bf700f22c224a6c1d3039a073c041807d15d1251e3008bca927f00a40178eae926f01b47d847fd83a607340e78c7d17da01ec57f439b848e4fda14cc5eb07020dec2f2837305fe0e6c7a487fd0532142c7a78f75124624dc781477b83a6073c3bd47fd927e0e6c1c0837b0ff924fe1cd837b06e60bfc1c0888f020a0a647a4887b039a07444918d7e926f135c6e4439b8736223a499cf3528a50e6e25f839b1d9624b67a787ab80d602421cdc92d06f60dcc17f8f4910f619f401e93c90a9a0dec4918f4f1efa007c3d58f4512661c7c1cd87030c0222e45ae94bd1ead24ce038837b070a08ec4998f710c02193a499c42b04663542496c92d000a3d3a496c00d0cfa24ae1c985fe92470be47be491f8012536248cc67b0bde17942ff8ac50c02113a48ac00b29b123b61c694168977041425d48df8c86536244cd3b7045e53e243dc0a91e41213676b801d1f091f9e01281dc8123074c0e794d9012202723f2cb55285e04b2054cf49278202a23cdc39f014512ee0e781d109e204b2072c43b165d02a607280a9289e003401c810d911e4d5c41c40e586f60dcc3f280a903a207340ad944f02060a84072854d1ece04340edd42310b9043625d84b90a2a401c26a8f1e81cb07340e8888f01ca1814086879b03b605523cdc7e7021b03943cd81d50219039644780e5289d1f9e160943301511e6e1c081cd06e60744162815a81cb17942f581030a0602a401c867b076e0e040e981cd0bde07441f980530f361bd40ad86a905421cc41458807104e1f9c05b80e51fd63fc47bf8f43083a213476e47e78c1e3f123cdc03903b700343f340a987020e14054944f001a223c44c81db10f62b1410a85eb03a607440288f9283b71e6ca2780a9016e223c0068ac503b52266a27879b016e0034054810d1f69076e7e286091f790436562888e815302a4081944e81533c0c1bd8381053217942f585050f36074c0e681cf03a23d5c7ba84d5186e2ce45d28ca1021a0dec1b9883905fa311c01e81db1dde15340548cc290a315343f2479b9f9e1e6c43d8850911f177466e479b8f363e723f3d3570fcd21ee0e681d1027a055a436c86d1c1e04ec656486d827e04e466648519fee18247f547e7820e20e2015c02b1081) (ReplayFast.packedGroup 6 0xe5c43f84e110c22112120c5e10bbe012c1fe41df8bee077c11f41e78312049c2ea88a110de18a43e3823f2a2e1e4411c837104fe09d4140858b120a27dc55a81ab014a02b40df899c824f0c7c2b985f700e208fc1d9823b0c520dc412f837f05020a5c343873b0c8e16642c5816503ce2ad455c8905062a126c093872e83cf0c7c0388f95076608fc314823b06e2097c13a828106fe0a5c343873b0bee191c2cc858b087e059408989f9001a04b42fd8773021622244e28aa113fe079c52081e304810bce2d084b50a5655c443a42418bf600343b981d505fa552499541e793fe24340ea80091616054455780cd134e12d4056913282cb25bc4ba88dd12e213ac24d8241024f0bcc46241138bee16442c98165024e01c4089823f063e077e32382810475049e0f3858903be16542c985910012384c2fb84b7024e193c34384fd0d42538c18f836f059e0b9417382dd0fbe25bc4ba891312e6256427582411186513464886bf12d91ff601d816c8fbf1f7c564876d05fa29044e28ab9038e15cc0ea8ebf14b64cf4995830d065e06440fd941e8fbf1a1c2b9831515e1079e2ca85910c52079c276c239047d049e0908127021616240ef81650b2a164c2c880091c2600342fb84b70c9e0c7ca128e7106de0b3c17482dd09da1ff43ef893d128a21bc62288c710e61be437f82ff11c51ff655b8ac910de311446388730df21bfc17f8a588fbf15cc2fd853d0fbe27143fe885185fa1c6a3fecab903aa0bfc52d933d26560c340ff87bc8fbf17542b9831510de1ef43e28c451016231c0b58873026a1be417f81bd0f5a28ec09c899c8f5b1be40ea86ff267a4cac0ff89b289db15cc4b789751226253c4b984eb09da230c396830f05fa256a3d3c5a309120222276c53d0bc2177c405816f007601141fe895e89d71be437f82ff12b512de2ca8591217608e6004809d047202820efc5fb001a53cca59812082cb17842ea838109f60482089c1650b2227540f385f70b26193c08984232551044e0048e130bee164c2c8864f03ce05944ea88510b2a254403f858913ba132c2b981d526724d649b9842903be1f843ef87ad104e4f949e988810742044c09093a3021613b409385ed2736247434687a70b4212da089c5f70b26164432780091c26079c9ac81d5267216540b2895113c60c5426585730d0e13f4350872f23ca278446181130a725404a268fd683cf16540b285930b22275400480a10b12384c0f381210d421ff42758899115310ac21292a29133226421390ca9133278c31589df13ba17ec210840121ce275c2a88898884f17ec87290db2ac6354c6a790ff05e21c6a0f3c59502ca25442c989e3062a1dac2c489dd0b22275400480a11c2617842ea810b09fa13ec2768127123a079c4548427219522a64f1862b13be27742fd8421080243b44eb8721113343bc3288714884f43f487290f71cba109c29888a883cf17ec215842500fe4d2497d93751a9e1c84178871b26ed059600485950b2202842c485931c26132c2f085d50ae6079c09084fb09da049c0b2823303aa08c486390cb21861084033839d0c2643220b2c5f70c9e0024050816512c642ec447c22f10a34c04211930e82cb048408585f70c9e0024050831102ca42ec0418a81045e4c4c98785511f5e063a0b2c311038e2a2455c8945010643ec77290eb220644240c8841f0a9e0594a0088398a62206a0f3c5f70b26164432780090b2a02842c48e130ae61a1c275885103ce0c2418b8ebf1072223c54480832175223e39788c7188a0644041887b95022136117933c907325bc4ba895b05631bfc97041e790a21a8427e86870bee164c2c8864f0b2a15cc0ea8295059e0b9417382dd03ce25d44b9894f122625643b583130e5e09a40e488c31192390ca268c9105620aa499441e789fa0a5416e82e510a227e435086870bee164c2c8864f0012165405085890bc215cc18881e70e5e231c622819101062a045438839136e188c42641e783aa2a244e28a410106079c86b485189fa27e42fb85930b22193c2f08851151218bc33b8ac290a316442c984fd13f217dc32785e10c6218b4426c677150920e614a836f059e0b9c498853d114a1be437f82ff149120ce4ba863112c51ff62f085d50bf617dc1c083b50b2e1aa23f2c5fb03aa381416447aba0de423415690788f370b6431186e28f27099c7fc451b8a52179c0e4851b021e34fc69d8d351a8216842a0876f0ba621d46a187cb295e513441882db0c4206445a380710f3605b428f83e08a3714a42f3851b0f5600ec3f28d770f261dbc07f810100e222c42d685a9190203046b447e5807614a42f381c90b421f9445485d300e21f2c08087d717062c8a3f2c15f0ede35f42a081331e091eae29481c91a7e16843d585d306ca0cda3d5c7cb0fae34ca356c27301d1146e29481c90eda0b6c3d5816f298a202c45688750b4235746bb8621168e146c35647ab8eda14a42f3803b0f3601c445888a90b5a16a464087931ad2030407f479b8076040469a804116411e4e6ae80411655138e1e4952f0b6a07921d5c5b50b12138c1d581e5060a52aa3c6c38f27391e06081817102ad0846107821103a51dee2cd946c8d6713146ab84c8844b1e04112469fa5a60be494a465f8c1a4b6a321d59b2581181e5198a35002117c6032845d1dfd17be00380d08bd7))) (q (ReplayFast.packedGroup 6 0x109a3dcc6310f7113ae2fb83b51492247c275888f221110ae0048419061610ac25b888f0e5a1ee637f8a80896f002420c82350c624cf4540442b8616226446f8721122508e60908149024e044c2fd800d0bee002409682e7052e0c5c11c871b0e2e162c050864f0856278c5508a8914b621143178ac30ca6087c4ff442b82260484006812d05ce0a5c4408309021615cc215889b118d10ae093814902260484006812d05ce0a5c18b85fb04721c6c2c587170df222042ef8873192612dc4ec86890856278225bc5df0c6229ec3448a8708571d5c3794239910212dc0898121001a04b41738297062e0c241bc836d0216052409385730bee08e47459427076a111c55c89dd14a61dac496890500f21ee444c8c451226231c48a4239910212dc0898121001a04b41738297062e0c241bc836d0292049c2ef85d50bf610ac3b9858b1572277454d8a53127e101c34f8787237608e42688721255124fe3b5810b0ae624b448280790f72311446388df2162134485b492d838e042c2f0857303aa04040b88049058626fc51d8269065e0b44491c36b113731140c7442b82260484006812d05ce0a5c18b8149024e0024050889b0856247c11989199232244a48fca5b0c62292248cc23105f2431248ac72111bd244e11890d091bf1cac17c90e08857226c2fb81270292193c0898121001a04b4173829706f217844ea89e30c5619dc4ef407f93aa01ec215842500fe239c07e893726ee4d246a992fa913717dc09381490c9e0024050888102260484006812d05ce0a5c18b83790bc2226c4ea89d913a2226403d88e70202012c4e9839727020be49a6489b8bee049c0a4864f001202843ef4899a21a0be486f4881896e052409385f7001225444b7858b0142193c41987de908b17dc745855b0aba223c88490eb09a2440a3efc3b324e512de0898121001a04b41738297062e052409385e10bbe17542fd80090a9a131c2ce871b096e52046718447267a543c3ef8951108a25a23efc5fb022600342a684c705ce0a5c18b81490e3617842ef80090baa338c99e812702425204314810b0fbe13e44e888458482134411790b689f313e4268869e8fbf2a8452787d70dfe3eba25bc4b70bbe53aa276c613017112de0068113024204b41738297096e044c0a4831709d617ec2a6871b001a131c09384ed15421e5e34f84b5155d1e1e970823124f113b637f92e124f208c44ec868913c113ae52d8a590d12293a25bc00d0226048409682e7052e0c5c2a685fb02921c6c2ce830906f20db409385df0baa12dc1c384ed09f2274452d8a59149e1dac29a878714ba1bec27547878012153420d85e10baa11ec32880fd037e295c4788989093601e444d44f9a5ca0be494d44ed8bf6153438d895112ea256c37f84eba7564c8411a910e896f00342a685fb0e36131c120d2c5259e1544972423984624b720a4c113001a0c8c2cd81490242523c14b41498b1a00242cb84190bf6044c00684c70b360c8c09385e10ae61a1c34e873b0e66052414a810b025a08e400480a103aa0a6c99e932b04820ecc4a84241876627644f089d10a6a1f5c12087c4876708bc11890ba84835134308860d0dbd08e64ee8ab715362a044b783110a6a020c0e381930f8a3114a26886109c20e5c536824105fe08e452942418eda0cb41b88241137e09a416c836a8483013ca2d423983aa074c12f823905b226fc027821684731db40ea836b0dc20cbc35a82c51475052600480a1083217dc1da85fb001a131c1b7837f059e0b9417382dd05220bfc0a489dd127a2a6c540896f021e020c84e90a10842426a0a4c0090142075499e932b029225444b9894f122625644ad876d04d207fc100832f061613e41598786829317dc1da950f0472040401d8241076612dc543893102921e5a25bc083084610ac48e810f23c90ece4ec808314f5090699e8025212e090485d90b5216e0884860424189a642da11cc1d526564cf4028823911ce23e447f88d911ca0c4404181ff0cc908e62fb83b52a1e0754995933d03ce425c11c8939137600fc8054239821e134c48d81ff2025079e03c807b13a9049e0f381270b2e166c39d84ec83cf0c7c089800d024250941bf82e7290e08ea093c31f022617ec2fb86a905d20a540f3854d024e518c0ef4127863e177c2ea81272a2e0596203823a824f0594089831f0bf617dc35482e9052a079c0858687024e0dc413f8239121a21bc62288c719261be437f82ff11e108e60898127063e17ec2fb86a905d20a5408581e70472059413e83b30882097c1b881c7001a15342638687048221bc3e38c450f22231c64986f90dfe0bfc52b849b0f5a03aa120c1130d0e15cc550824115850ece13f81c70d0e15cc11f862911422a84561890d04831dbc24d82f3155d059611c859903ce1534343831f0bbe17541208629080e0ecc11d837104be0592120c599047225c44ba876b022625a418f85fb0bee1aa4174829503ce042c3438573047e025c46e81cb09360bcc4b6423985021904a8b41e783ce08e42cc858b12dd08e618f85fb022617dc35482e9052a042c34381270ae6003400483b503be065c11c809d025a25a44b18629048212dc4af41e7863e17ec08985f70d520ba414a810b0d0e049c2b9800d0012062409681e715722a842c58e8b1512077c11c809d0c52090453a84b78a66) (q (ReplayFast.packedGroup 6 0x8e4512895502921a1c03f81df942a1a240878a23103e24920a4c07f144a17ec0ea85910b12287421584270b220c640ef8071029110ae2fb81d50012028432789cb045e435a11cc2390b22162403f85730bf607545128955143a0c5439788c7188a0644038822f1396077c18c84278e36281c37f928c847301fc2fd85f703aa1ac49444149853617ec2fb81d5001216442c4871506920bf418c80a10c9e435a093c07f0bf607540938149047208fc21381df063210ac2c4871b251a49ec17c8a06885701fc00681d50262464a213c68700fe17ec00681d50b221dcc2238131236a285211cc07f047208bc4e5423980fe00342fb81d521ae42643278591026105260ea928700e2177c2ea81d50012101c050822924f601fc2b98a2512aa0c540c98c45118e21cc17c8e9f29ed049e0ea919300fe00340ea813109fa4a22089c9c51112253a03fc5fb029208e403f81132a920c5c2c591110e29044e03f858b022613ac34b87970dfe2a6c213896f024e003421585fb0ee608e4343869f0f0e18a4223888909a608bc934478780e21e1a3cbc07f0b1610ac14d812700e200342fd877314a6213421f878784661f7a34bc42b024e08bc93c44eb8292044c550807f0b162ae4006829b0bf61dcc3cb8a5a824f003403f858b053617ec3b981490226049c5508a5b0f2e2ae2093c07f0b160a6c0898697024e293c2758a9a8d2f109c03f858b0536256c4b784eb8dfe01fc21585df0baa1e1c20390c0824f10ac189807f0b1617ec0a481130bee08e435482e90baa15cc3dc84eb024e0a541b686970dfe1bf44ce8abd06661d940c886cd0f822a9c51d94ad0b5a05140d746978bf6052408985f704721aa417487b909d6049c14a836d08560c4c03f858b053617542b98a5313121bec2d38a5d03221d943e086b50d9a216c5288a2d096a05142958524824f0034213807f0b160a6c21585fb0ee6052408985f704721aa41748687024e17842ef85d502160a4c45086290c5a1a5c529883328ce08c499e469780121bfc37e8ab5157a20cc04d828703a60d4c10f89f689d71ee4004807f0b1610ac2fd8149022617dc11c86a905d21a1c2f084eb02160a4c45086290c5a1eb437f86fd156a1a5c55e47ad801201fc2c5829b0bf6052408985f704721aa417485e114a6295c37d8a5d0d2f3e441aa81d31ec60a1c32880d089d71ee42158313001a109c03f858b053617ec3b98149022617dc11c86a905d21a1c09385d50ae607544fc829506da06fc0de813510561a5c22084eb04261eb46bd87b68f5b1eb437f893d110226fa3d6c00d0012294c47189b30f5a1efa34bc3130d2d2206087853705ae05aa415c5d5084e17ec0a481130bee08e435482e9052a0db40df842b06261a1c09385df0ae6061c2758697832220cc62286290d2d1ee6215831304721a1c2b9888089d70024415442b80fe162c2fd800d0ee60524093811313c62764275842a8abb31ac64944eb829201fc2c585fb0472552438a8317222110ae215829b13a110ae4ee86ff08564b4a03fc4270292049c08985e10bee00241da859d0142193c27587b913aa278c4a889d1111e01ec473855d113618ac4ef828700fd226e2ae8899a5320be4970455d8aba22a495484232585223e09381490f72278c2138951062a13ac4e88009014208e4343857310f61be4440caed192521ee86082f9215d1ee62fb81270292193c004842701421ee44ba8a89010620ca422c231218e10848654833876642b23dcc4eb0bee049c0a4864f0012109c05088331492211443d88990f720be411792f490f721142758833084e258c0a48009024e02842fb864f0bc218b4542887b03ce23e4143867690f7246452448459066109c4b18573029208e43438009024e02842fb864f0626178437c8c93118e31143ef862d150a08cc0c9810b13f219da419c6310292109c0048127014217dc32787de8f732264117931c89d70a6c18b81270292044c213859d04721a1c37c871305fa0d1c27589e312a227944bd8c93117a50f42ed44eb862e052408984270b3a0bf41a28371065a506c2ae86f9001a17ec2fb82390d520ba414a812d024e193c00480a1076a17842758233111e258c5448a3113de071c188887303ce1dac13088c911f2390c08082d1009226da275c3170292044c213859d05fa0d1c19687130df217ec2fb82390d520ba414a810b024e193c00480a10d0e15cc3ef88330622064c3e08c45287a231c2758c93151113ae3188acd134e16cc3a944278bf6052408985f704721aa41748687024e15cc19085990b1e0a5408581970246109c25bc2fd05360d2438a44278bee193c2fd871b084e274448f87de884f17ec00684c70bee193c1da84b713c61ee421344b78bee193c00484190bf6003426383b509d6109c25b888f10f513ae18789dd123a276437f85370e56230c43084dd085712d44ed42398292049c08985730bf600342fb81d5001204840858239064216642c7819702460a5c32784c708320dbc16782e905ca0bf438d842b13c6277448e89d913a227844d5932b267a1bfc29b830f0d120804452442b8bf61c6c0048419001a131c2fb83b503aa13ac21387b9085612dc461888f101629ec5408931136e4cac99e853703fe05ba3dcc00908322a2455c888f046a4cf2213c0090832226448987b915122ae499e950f0842) (ReplayFast.packedGroup 6 0xb84162834313d61c7417c92e68f9f0d0c9ec47b98f6e176403f85d7060216d43e786130fbe1ee423e93548fbf093423e91688f9f120c3db47b983aa04d416480670bf60aac51d8a431c6a0bc4380871d25cd156e2ad924a8f6f184c1e492ba8f5b335c32c473b8bf6003439d44e78bf6003427384c48f2f0b843c3c34f05891dce38486468e7714fc26246ff8ac217dc1b983070ce2191c38486588d2f11ac0f24669801a07540ab951502b9156e0ea8613244913e62fd800d1e5a0f2225bc1d5244a111e306925e888308bc00e87ce884f075401d803f084d10ae0ea803b03fe109e10b89ac883f212c22f42398bf617dc09082e728e9052603f84a507e60524227423583aa085a0fdc3f7029e07ec82c905b07a206620fdc1d5029e080c97583db033329cc3118a6e829f27044e186211369052603f84a522de0792093ca93077229ca089c14f037d01fe093811300fe17ec00685f70012165c2c685930b360ed420c8a1d098e285409881d70e664cf2093c11300fe17ec00685f70012049c3588a15029216642c783b50832287426381d70332467499e414980fe049c50a85fb0bee1ac4089800d0262052414d81fb1d16156c0eb41fb824e01fc0068131142a17ec2fb86b10226131c2ce81d7088e112411f89cb03d31e1c856414980fe00340938131142a17ec2fb86b10226281c0a48e8b03ae156c0efc19d24f1075e8d592fd262a135c8d7414980fe281c51281130bf6287438d86ff24f1049e089807f0bf616240938a0703ae1c6c17c9278824f01fc2c88589144a17dc093842b0c9d049e03f859512aa164450781130012049c4e580a10c62020c8664127801208fc18c8126822701fc2f08009022618a40a48a250462272c11f81df0b221654507809d0c5609fc33b8a2083bf044c314807f029208c44e5823f0bf600342fb86b1142a509c0ef8a0f0b161dcc22084f9063208f41b882fc83bf044c314807f029208c44e58a250bc218ac92d8a208293044c314807f0bee00242cb858d0b2605245078419076a08fc4e582351089075e5038a250bf6287438d81de829300242cd80a1013a0c9c71d41279c760272089c07f0bf600342fb81130b2a16642c7859b0d620ed426381270c8e193c14081d7032e28540a492cf2556134c8d141498226166403f85730b2a163c2cd85fb0bee1ac4093864f0c8e0a040eb8071032e024c50788eb092a0ed40ea800d098e28548da8a250bbe1a245118d81135a07ec0ff820101d61e84421843109a2135c8f34127822616642c785fb0b2a003426385f7076a01fc2cd86b1142a4aa409384b723e24ea2093c11300fe065c11f89cb045e42ea089c07f001a17dc00481130472049c0a4841f02622854213827d047e08f4a1383770632516c0f4858b141e027434b804d124a282c087839723a5109e03f873b083f052411c812700fe289418a811303f215cc0048e130b2216245078a1d03d20bc421589cb014208bc115842721f6100450986690f8e311444888c710e6154437d9103145213a48758651083e19ac510466983260ac66b28cbe83d3287451285fb140e1c6c1584149824e17dc33485910b12193c215807f0472049c2fb86690b22191c32782290b12287450780091c26289418a85730bf6281c38d86ff02924b24396929f0802231c5098c450caa063c4f381e91dd119a611c8127022607543d6827d0f2e19a411d479780fe28542fd85f70d6228942ef85d500e2101c34b8d810f2d1eb603f873b942a17ec2fb8239024e1ac451281130bbe272c39d8d81045e1e5e4928a23021e1a24450473b80fe044c00681311732282c2ef82eb030e01244758499007628542fd85f70472049c3588a25062a15cc4e58d81045e08ac51180eb0d123e8c3d04737863208ea27cca1d0bf6281c38d84f92a1d1a5e17580090142027413e804928b519a61bb82148227049c08944eb864e18fc14fc2810479049e093829e896f474c8f891e8824f01fc2c98a150bee165c1da800d0262049a14fc58d00fe28742c98a150bee165c1da800d0262002420c85fb098e0a6c503950f0d3e13e4269873b2341049e399873725ba4aa426b91a0822701fc09381130b120a7c5128955135a0c540e381fb03fa080414d807f144a1dac2b985fb0df21c5439688c511922244721824b13ce194c3348a20885717ec18c84b6884f17dc004864f0142437a14fc113024e01fc4d685890bf61c6c03f8a2503fa07ec2c4807f0ed608e40e38315140e287437f8873253e232417a8e42853b1224200846083bf1bfc94f411380fe28540ef811300fe003409885fb053e472421391c309a2471c263855b0536472c14e8a06884f17dc22383b4853f077c089807f001a04c42fd85f70d62049c2ef8573144a25544d6876b062a1a240fd81fd03fe288c2138a03053e1b3450c8a290a56071c03f85df0ae6063c19b8c45124a0dac64583411305109e0fe81fb038e0c543b582a51245077e089807f0bf617dc3588a2503be2552089c12700fe044c4d6807f001a04c40fd81fd040208e451281c700fe177c2b981d50ed60c5439788bd1192216c721832d084e0a9450a8a03021e24941708c8b0c36184c50c82c5130604d42d6852b0d6a149a213c5fb0bee1ac49b0423980fe2552089c07f001a04c4093811300fe17ec2fb86b1040247b2093c07f024e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e439740e59ab2180caa0830501c9007e00c801f2019058638282270e96091c330409785c617ec04b83e902c2175c2dd86d90ddd0bfe2a2849f03c9058617482e314060fa417f807f05da0ba4177816103ca121c251849f094225bc37588eb144224643128a0a923309bc0ea906f12e2078c4f346eb8976246446c416185fe025c2fd800d0bee075417682e905c60bbc37585450a8217140ac805728ba13143d58427124624b40b0898f855e5152213c1d5128a20221f4c2ff00fe00340ea82e305de25cc21389a313b220241f481e50dd625140ac893e87d3109c17f89d91012268c4b981d505d20b8c17785d7131e0fa449f83c505564f3c83449d992e6025c03f85fb05da0b8c17780570a8a52740f287610db1268e17482e3140525f64be94e720792666138826913bd263e006815892fb07544a282b320f524b60ea8923125224e449691b4884f00ec4b982ff00fe0ba4177837f124a109c02288eb141603fc2a281e50a8a453c1fd497385fe0ba41778973124a109c02288eb095a282a4b9c2ef05d20bb44b7892505c6280c17f800d02b2286409f893e92e34ec40528d2c92df0144256805692d317ec36c496791ca01444dc891b13620034004815512f2033c09c80af2035256e156894da452145491649498946127c374c8e5085701044da4097812e0bfe17682e9135906964db89c111ca17dc004809f1356192c03e862f202d025e17f81a5012e1ba437682e905c60bbc2154945855e0aac839493f83aa251481d47ab83aa24fc3d58945a05e0804818493f83aa248c496920d127b0814911492d83fe24b2215c07f001a07545018925127a07942de8155192e28643629225243610ac81e493d8946127c25084bb141624f451042ff834a025c37486ed05da0ba417182ef135a24fc251849f09420bfc25d8a0b144224f4501493f80fe17ec00681d503ca0c042da85bd1292290c0aa84c911be2acc23e83fb110229e40228809055a40f249ec6250f5524c653184ad11f924b610182ad2631248e97481ff040a4c9a0d2c2e905de06944924919808624ba385d1a9040646c217fc2ef05d224920d2c2ed05d226b40d282ff05d200fc47541a592320bfc04b86ed001a17dc00482e905de0ddc1bf81a5025e13fc34d83fd094a12ac323823d013e55420d2c0970dd21bb417682e905c60b3c1bb837f0e161a6c4d6880900fe075450188eb1426248c50a848f04de41cc8138537055e043c0b689550f7606943c895568e1717ec2fb81d500121ac449684ef0e16129425584170c8e08f404f89ad1012248c507906b21a641c2496c9ad03aa20241e4892320e641a483685151431246617f80970dd20bb417482e3125a28bc4da84bb12321eac491820120ad24b6496804500822392496c3c51232248c83d860f20ed248e50189ad0f560ab4100906092330f140ea90730c1e41a23d5c1d50f5524564418851119a248c83748cd8402419c1e89068919308048134851a0b6417c82c4809922a415a25dc03f008a23d217fc0970dd21bb400682ed05d20b8c177837706de12ec09784f309fe1a6c40489251192176425482ff0bf62144004841700fe15a2464c8090bf60bf417f871b08da1c5a25dc2e905de12ec49248839232115c48a44bb8dda025c25d82ed05d20b8c17788cd11060f14464491f8bf6003426442ff85fe280c4d68a07141601144898915123e0804491c2ad2119247e0ea82f920e924560ea891488af115c1eb83db268d246682b92f107ae4bca48ad065040241e2489ce2320ad233603f84ad07f613e40f248838bee53c225dc0970dda220c254837f020203fc1e483fb05d201fc0f28009119a16dc3ae84bb143a4f3c05c48cd895201fc2fd85f71ee6368c225863d1199220e04b82ed05d20b8c1778883124a0f142fb83b1119300340ac93cf141607544648913008a4c12489c9b1027e26f2454c8df119222a246fc8df147204e44cd48df827604fc4c348c9a47249141ed90369153075443689b514d6220490981ff206d226e4af896d0772259a441c0970dda12b41f4c3c907f5025e37486ed05da0ba417182ef012e1a6c03f805700a212b40f2803b059e280c49289ad144a0fa41f9888313ce0f2450c85bb120e28a2441ce3327610fa63b589250392280c2cf803b001a07541d283e909de283c2c18159143204fc298816d1016220443a81e30912124c4f38a130caa2882440d21d244a1454910470b80fe07941f984f90a05025e37682ef05da014401d85fb0bee0ba4167837706fe0dbc3588097110203b49d88a150e1601c40048189014208f439882ff124a4bb4503470b80ae01444f389550126272c10f8a0705fe251c38594310cb5220617782ed00ae014425686ed0bee0ba404b83b507e601fc0f2837f229e31ca0a4c10f066d025e006812f00ae0144256803b0d0e0b3c1bb837f012e31cc7a0888100fe0fcc23a8450812f17ec2fb86b100ae014401d8687059e0ddc1b78071012e025444181490e620bfc50a8955111e1994492488f861a0c446994883807622061ca8a1512aa220c492484d9a3615f4689482b85ea16cc415478783aa0b7c3c3483383aa38b2415c2f90fbf06bc7a387508f7316b42d98ab28f6f1edc24186130f6e16d42ec807f0bae0c042de87b9253a00343ef882b02ba12da415c5fb001a075416481570cd2) (ReplayFast.packedGroup 6 0x203c46a82fb13ba50da3c9c1e50b3e0ccc0578d39060216d469e8d471a7e1da4380850d10e221ac41a8795103223540d7850f0ea114362aa8557096a0ffc7398d3a89b734cc0f2859f0f8250f4a56886b01c212f463b8333015e06bc69c83010b6a34f46a38d3f0e021d4428c8554897b167c2dc85bf1a7e351c19a861a81c31f0443594ad287a1f2c6998c190b3e071c69e889d18ee16e42df85bd1a7e351c69c8769066a1c043a8848f0aaa14342e940db86460c9c07f8b2106523064184837906da175c29485450a8e036c6a18d3d171a0b6c07180a501c21ef40b7807b0f7634dc1fac7910d5a350415bc63d0ced038e0c787c5101605ac3e48135038231da070c323064e151c5c685451a860b6c3b68d3d0652306406d8529038e0c74699837706120de405282b701c2038c0c787c5188a5004405836b10361f2419885a918ee34bc0658d38856f151c5c6803f19ca00ec2a28d4305b634f406d852903261f043e287f7101605ac09f8d311fb2086c69781e10662099412740ff86520c9c1918c19038e272c18e8d33139a0c241bc84bd171a0adc294854501b6350c69e876d05b60fd401d810101fe01c40c987c5188a1f2c40587c918ee02fc0608d2f1a721e4c2d48d410ba6122441743f585b60cda15bc323064e27344e584bd171a0ca460c830906f20fd4080803b009a339416b84db02160adc1d944db98320cdc2988d3c856f0c9c191837907ea04040268ce5007631cc12481e5139a272c25e8b8d06520ddc1b684db1026142c1d28d370dee350c3b6853d1526339416b859f1832071c2e994af02da34f409a813f027634c415b8c76902709240f284ef10252a4e24484831a71204e8a783f289b70b5c12481e50b3e0c9c19183790a0651bc1d286870e7a1a6c69b86771a8635043b686230a7a124c4d1956087eb09240f28323064e27344e584bd171a01c41fa803b009a03b467282d7064e0c8c184832918320db40c887c10f8a52b440584db18ee06e469e81350a6205b226dc59f064e0c741918d33066606bc09d8d3c87eb0c8c19389cd139612f41bc80ff0492079403480a500e2167c1918327171a0ca460c831d1a660c2405088131a760ecc29b81930f821f14a5688611a7a0fd41ca844b09c2136c34384b50e8234fc38485b91a8e31dc19a81b087eb453c1fa489d866606c2409d14f1d1112f61bb83790a8e012c0c28101030e03fc08193b884930ca4193832318320ddc18483790bbe165c2c98d3704921f143e3880b0f2212f4409804b1139204e60c8d3b171a204c08080ff00d20282409c03b009a1efc67244bd983234dc25e80a3164201ec24a88130266425a409c813113b06140c381030261204e01d804f01d609bc67244bd82160ecc0c38b990076012c6728b2100f6125413780ea849306440c7807b02160ecc590804b030d036e29f85470765030e23d845480bb0c9c191805d031634e418e8d3306660ca460c876d038e272c4e6830906f215cc2e385810b0a15ec69d8d371a7e16d420681e51a7a150c29f8b8d1a6a04ec16d81af0fa252b440588130e0a00ec0208b21020203fc04580c3002234bc25e82670ace350439c94ee80bb0c9c18e83231a660ccc1948c190bb2179c02e85850af634dc69f83070952129c24e8d351642350469c8621015e06c4aae87d280bb121c193831d06460ca460c876d038e1c7c02e94ad01b6206202ec4870eda071c02e8163a802206c06dc52f1a7901766998333036206bc01784871526132c3b683090322063c02e810b003605fc3c28b8d113a092429e81631346036c4568b21095e12b46a08d350c421a3c3724a938eda071c1848d3b0a6a206c2e994010f2a063c085817f0765062e1938323031634f230dc7010ea5062e193831d064634cc199832918321db40e3837706120de4297818b295a186c40c848d09122a82417ca931a6d186e1bc830906ee0c8c193832918320c74699833303161f44432852f06da16042bd8d3b1a7e186c2eb85430a7e2e3469a813b0772149c35a86b71a8e1c243b2461b864e0c8c1948c190af634fc2b9861b03c9062e297876d038e06c40d780a5015e04d409d8b21171a03f407f804900e200ec0258ce51a6a189c24583b907c220bc3f4940110ee062c2c0810b29ca34ea30dc327063a0c8c69983330652306418483790b6e34f46a386b7280a233c46a94010faa06c40d780a5015e04d40a2813b164234c45c680fd0c3601c4085818a956f1adc3a84aa78d361bca550cd3715373504549c63d29dd05fe6998333038a0ddc1848379035e06c409a80a5030605fc5ff85e70a52151c6a18d3d1a6a1db40a28d3115262c8402480fd19ca01c416c862703221f1462287cb289a0dac65386e304c634e435b8d2f0cae351a549c76d014a34cc19981c5061202b424c8d2f103650040c880db103a0b645928ce494f7124440d9401032201c403d80fd16410ece5c6810f1a7507a61d981e894e302b413280e894db29b45388c550aea315a538c5770afa3182536c5810b0a15ec7324a6582720b4c0b645b1838a123c05785b094c712d42d095548b6316c44534a6182a2297e2df81bc946b152417786f293bb1b143a849d9892619aa106c5a90419268e0e4853d10f925c61dc813f0a4d1ab624d86ac925b2464985823321912466118822f21e51c1609d816c87d3)) (q (ReplayFast.packedGroup 6 0xadc0e18d3881c30c9c19180e11a8e006c69a80db1a82125c039832918320c741bb830906f20db4294817f0336152469e8b8d0766146c38487650d9a34c409f82d302d6038c3dd8f37112208547378ce483370c9c191817f1a7614a40708d47003634d406d8d41092e01cc06e83291832071c1b68d430c42092443e8819115a22544358d3d03361d9435a866d06c21b8a0cdc32706461be4384819b1a7d092619383230036036c6a0817f01c2351c69e8327064634d46a18621065230640e3830906da16a42d6854b1a7231dc32b8d2f04ce52445308d3082ff0c9c19180e11a8e006c69a80db1a82125c039836d0a8209242a18d3d1a861c245c686210eca1ad46b387ed04ce16a469786571a710386193832301b63504039801b1a6a05fc0f280e10a82350c31083f481c301cc0bf81e50a520c9c191801b1a6a036c6a0849701ba0ca460c83090aaa350c31084bd01c218a40e3887d112a199a2aac529038e152469e83b30b56136e2e987cb031d05fe06e83270646006c69a832918320c74699830906f2165c2c9858d1a6e34ec69f853302fd12f61938323003634d429c807301ba0ca460c831d1a660c241bc84bd03ca165c2c68d3702fe34fa25ec32706460c746998335003634d429c80db1a82125c06e83291832071c2ef8d3d0b561adc43e88d5115a1d4436f86f90d0e1d021fac3270646006c69a80db1a82125c039859303ca34f42a185ab0d6e1fb45c642fb866a16ac35b9484856f0c9c191801b1a6a036c6a0849700e603741948c19063a34cc1bb830906f207942cb85931a6e34ec1cb853302fe351c32b8d2f1652225462288110fae0f8c08583b30076061a124c3270646006c69a80db1a82125c1948c19063a0c241bc8d3d0a86146c5c641c39a7614cc24b81c70b4621f42e988950f9639bc7f287d70322339459083b300e201240e140db864e0c8c00d83790492351c32880db0cee0c9c1918d3b1a7234d418e8d330e7218f431b8d37075a0e5c69e83c507724d1c17c936e81b70c9c191801b1a6a09246a380730ca234e424580db1a8614e406e83291832071c4e589cd06f20db42c981e51a7a150c5c686770b521ce431b88750eca17fc43286b50d9e25c46984249864e0c8c1bc8249056e34da124c327064603841938323003634d4248831d1a660cd406d8d430a7203741948c19038e2064a1e94030d6e34f20c5c39723ad05fe24881c70e021e9c2d28a7b1a72174c05287cb0f2a22740c88c7700f6030459040ff8b4a517a070c5ab1a79036e06e83270646006c69a83291832071c4e589cd06ee0de4042867701b61cf431e8d470dee207c3788d370a5215045c683b30bfe1b2c2488d3d1a6216ac169813f0f4903761918327139627343b787690eda35046a38d4301b70de404283770cee1cf42ff86c90de1021631b867680e70c9c191801b1a6a0ca460c831d1a660c241bc85d50bae01cc69b80db010a1da46a383010b6e34e469f840108263d8206dc5d7064e0c8c1bb85330a7234ec6a180898d361bda042c4910b3e071c53d85d3014a1e5444e8c770b7216fc2de8d3f1a8e34e4380808880e70c8c193831d1a660ca460c85d70b3e175400d8d35038e0c2420e80731642021463b833301b6235c06e80e10ba6122c69c83010b6a351c30d8d3e81c30c8c19385d70baa34d43b48d47060234e469e83b9078a3d6206ec327064614b469e40db86120de43e587950322227403880a501f902162cf81c70b7216fc2de8d3f1a8e34e469e87010ed20cd42458ca70a5a21f440787cb11aa0bec0c7819113ba017c14580850f3a1ffa039c323064e0c7469983291832167c00d8d35038e0ddc184849900e6036c5c6853b01ba31dc2dc85bf0b7a34fc6a38d391a7a1c043b48335077221d443e883111aa0f84304875081bb175c2cf85d5066603740578d390602351c69e87690276387a06ec1b10fa652b43c8881906d203a206dc30906520c9c1918c19063a34cc00d8d3501b6063c085837700e612642cf81c706f2038463b817f01ba0fd43e940e18bae167c2dc85bf191634fc6a38d3d1a621c043b483350a5a31c44ee40dd8932175c2cf85d5038e02bc0bf8d39295a0c046a38d3d0ed214b440c40db893234cc60c85d70b3e17540e387c10f960384a1e84bd18ee02bc69c83011a8e34f43b4852d0ba501ce6998c190bae167c01d8041171a50540c381350216063c3e0943d295a12f463b8333035d006e19483270646306418e83770612092407f8b2101b6079426d818f0322042c038807b1a6e006c01d818707660e94889873d08b1006e1848323064e0c7469983291832071c12480ff1642036c0f284db031e0644039807b1a6e006c2cf80dd1a8e16fc1808c771a720ccc0d8848f0fa61e443568a711a82194c69740dd86120c8c193831d1a660ca460c81c7049203fc59080db03ca136c0c7819100e601ec69b801b0b3e1da406e85b90b6a31dc69c8d3d2006062c24794ad1a86206429585311a7614365c6869b103d03761848323064e0c7469983291832092407f8b2101b6079426d818f032201ec69b80710b3e34fc38080dd0aaa155c1ff8afd1ce61cf439c8d3b09aa4b9206ec327063a0c8c6998335106a02ae46a87528037006c03881e50b3e03743c98c770b7216fc2de8d3f1a8e34e469e83350e0202ac2868871106a) (q (ReplayFast.packedGroup 6 0x24231bc01d045e3a8230dc27704ba0dbc10d461585ba0b141b682968bc3219446845d3812e0aec36a43fd878e1e040ab817507f917261608b4b2a3205722d1c5a307a2534a2d1d4592569163e3f087e68af7015c02884ad07e50e8ea83812e87430e841d184231d211436413850c8aaf0f4c0ff8d148aab0b040ac881f0da9154e1ed82051a2914ee1e883db2105146e309860f0c1655cc88c41cf8be6073c6c1450d907e544a0e8c5f303a21322279c3c92a5e0c0226dc67d09e6131225ec2791f4d11b62e685c920090fd61aa8a5e87c71deca3d858f0e310f7e2d58ab6875f16ac4ee43898f920ccc2d6813b0f6a52b40d7436982a207021b2c28505be074a1b0c10f0b0222dc0c743278eae196a106c48b0419067e311819f0f350bee2d980b31ed90adea0194c1049d09262c38315032109161a987648387184c946419b8c8e536c325418789d213042f983b483070e341c9810b0a0e060c0c392cf09a6285a0c3c4d7142d060e1c683930a0e465c95292ab02ff135450b416387260e4499e81df14a903e67f283890d5903aea8f836506d2038e3d1816e81c31a9444a94c502d605bc020886c81bb0c5430a40db8b5e035e245887c8147071c2c3953710e501ce2998397288901760e3857b10f9006e193832306520ddc60c81c70036121c2f3805d1a76160403980a3164212bc25684a30952350469a8d391a6e1dbc1cb80d702160ecc0c380dd0076012443b8ce50fd218941f140d7864e0c8c00d80a31642017469d84af1a821dbc1848329183201cc2c08487038e136c19383230036028c59084a301c1028e02e801b06460c9c194830901b6028c06b8d35093e038606e8d3881af0c241948323064e006c02e80db183234ec2c08487031e1f1c44880d71a8209cc30b866c81af0c2419483270646306402e8d3b0b02006c06d818f0f8e211c3e28861014601cc25084a71a7234dc2d785a300f60e5c6a38d3f10fe138438486290d0e407a051cc1900e634ec2c08487038e038406b8c191a76160424384ab094e34d469b80a3072e01ec45883af1da903866a0876f09b5036e06b8309183201cc69d8581090e071c06d8d41095612842538d35075e34e469b80a3072e037403d8ed52895036e1d983770bce042c0c3803b030604d418480731a76160424381c70ede036c03d8d37094a127469a8d3901ba206443b885b0fd234f41dc83df09a6148a06ec5a91a79036e1398d3b0b02121c0758d7b0f4101ce69d852b1a79017600d8327064601746a084ab1a6a01cc29c853b0a1a350a039c329064e0c8c60c801b00ba35042538d370b0a128469c84af164212ac69a81c7061201cc08587c30f8e1f2c3c880dd06520c9c1918c19003601746a084a71a6e12bc590807b095634d4243876d06d2350c075869b193e010c672407386520c9c1918c19003601746a084a71a6e16142578b2100f6128469c84ab1a6a179c24383770612036c03980e1106e0e541ef83b91a7903861848323064e0ca460c801b00ba35042578b21094e34dc03d8585095634d403984a11a72071c878869b1a861db406ecca71a7901ce3e5819080bb006c2f3848706520c9c1918c19038e0c7469983770ede01cc69f857b00ba12a4252849d164234d469c85a31a7a329c29683b90f9621d43eb88310216036c1ef83e1072a1884878869b1a85036e01d8041030e2e3202ec327064601cc69f805d0b4234f202ec327064634dc1948c1900e634fc2bd876f0036121c0e3830900ba350c06d8b2100f6058c0c840db86460c9c18e8d330652306400d84870bce1dbc0398d3f01b615ec2f081c71396273425684a31a6a34e429c8401103221ac2a984b30d2a141206dc57b038e042c0b187d680e7006c19483270646306418e8d3300ba350c03986f90e12351c19a80dd1a6e161406d8d3c81bb121c25484a5093a2c8469a8d3904e618842d780f880e70c9c191805d1a86006c2ec84870bc20db403984a9094a12745908d351a7209cc29c862101ba1d0431484350cde159c44584b310b634f41dc85a90a421ad435b87651a8d037619383231396273434a4073864e0c8c02e8329183234dc2c280730d460c9c1918d43003617644e589cd06da34f406d8d4717ce1d9206dc52f0ede006c2438329064e0c8c60c81c7063a0bec699407386520c9c1918c191a6e01746a1876f0cc6006c2ec84870bc2071c18e8d3306ee0c241bc836d0e8218a403987651a8e0cd41228ce50c9630642c285e7090e1784301821d21e214040858105025634f4024852f0b562c8403d88b080e718a469b85851a86198c24386b5291a17cc30190f1021634f436a852f031e1f143e3944d11221e6c4428ce5275a34ba02ec01b0bce0ddc044401b86460c9c1948c1906ee006c2c08d3b00ba350c2a0808880bb0c9c18e832300e6351c1948c19003615ec69f85811a76161469b85c10ae60de402e8c770b72079429f8543171a2a6c16d8d351a7a1adc6998335168e232c4514073864e0c8c1948c19003615ec69f85851a6e160469d837908da14fc2a085431a6a350c5c68a9b05b60db41938323065230642bd8d3f0b6e1c243b286b50b0234ec2e489cb139a18845a388ab1122199c3148695203d006e19483270646306418e8d3306ee0c2400d8d3500e6037406d8d4101c207942c9873f0b1a1bdc69f8d430c42) (ReplayFast.packedGroup 6 0x5c420a8c84857f18f4227420b8036082c15f85cf0a9224922e7c09700fe173a15fc09700fe0afc2e7c6f50ec2079215fc1d5012e0bec4d68541142a057c2a28057001a025c0ea82bf0de251842e780451415173e0ea82c9101224fc4a28a02857f057c2a280570bee1504a2e800d0bf613140ea86cd0dce05642f791b5127e280c15588088417006c0ea809705f617ec00685f70b9e0afc0af820b0a82151437384c5078e517402b89ad0bde285450581d7119a420492e90888bdf17dca2e81d5008a1e4c533420b8bf6173c36c815f03aa025c03f800d0dee02240f2820b04f617bc585420b8bf601fc0f286d902be075417d85f70cee1a4431e916d06960ed410586610af6120caa1877b12aa1a644d681d509760d7234cc10f142917860af86e912cd0afe00d85e1057e207a2f0c92500350bee1428214857f17ec2e786d90d6a025c03f86e70d3607942cf85e1026a0afc348828704f623ac50c8a15145224944f3852b19160cfc4c18fdb05f61f4450988650b6a149425a8a1c8d2319dc39e81d28bdf3bb40ab45e197fe24922e7c097001a07549ee86f50de23a34a308925078e28640ea82c90b9e04fc50145cf83aa0b245018a290d8a497c305924a8b9711b442883db07a64c22236d05925fe080c975435da05623248124073892215f4039433785da08520b7c57d0a6621dc423887e826f17bc08d40ff81fe1b5c5a740ff808600fc5e1408580b236a46758b9b1b3232345998043027240dc81d83d12069006e07f801b0cfe02141bc837f026e1bdc2ef87250e9104de00d80ff0d3250a2042c01b01fe0214a14401b81fe1ad45a2816f0be619e434086c90d96207c19b86290c7a04dc1bb83290dee14a42a0854502660eb400d83b281331da42d59485066a0cec620401b9e1a0ca418e83090036172c1ae80991bce2eb46e08ddd010611b4794887e8b97378461c8ba71bae15f4041810f10fe501c0c943b3876637c21aecc3f186a30cc3b485ab109a0d7204cc5810ed216ac4269403119e2344a00880b0132043c2368193010636da04ccba31742020c04c446d821e1d021d9cba51bbe30dc6dd8df71baa07242c2833b04d31da42d5826886bb15f4134c491290904de19b863f103e2d1435a87450bbe164c2cd8d810dee04dc5c68d3d0a62351c60c8d3106060ecc7e38740826f0cdc31e863f0e8a15cc2c9859b026e0b3c1348cf9181233d46768cf30fb22e1c3b48311010616ac295813f06b90c0e19d875484d30cdc31e863f16861d142b985930b3604dc167826908da1ad41818c3b187230dc5b28c2f0b4a14ac25a833b027e500c1b5c5e10a490c0e0e38311010606443b482cf06de31141b58303109911b60998e031bee37fc61f8bad1b8214ac25a85a10622020c087813f1e2e0d7623688b0826f379c1678d3706ba30d40e383111bc236dc6ef8ba3026e14ac087836190161d021aec35d04d2344c67d8d11181a2e2409f852b06c105be0b78725066f19dc1bc874282df1a642ff40ff906e03fc37886910bfd03fe41b837f06ee0b3c17782e905da0b8c33b86290c7a18fc2ff8691293a1bbc2ef85290a821d1438783ad0df21c1c341870d02de03fc19b8dd319f237746f38e031b8237dc6ff830b065e09a42488577072e168425a8fbb10390cde0e48bac81ff0cdc07f85ab0ed221343a988d50b96173c67b8cf10aee1746248887c8b9707242e585d1173a2e8c5d28397116d173e13485ab109a1d4c46b87691c860c2c5cf80450b9d213619a833b1b65173e2d587690ea6234446b880b1c8605b4185813f1b6503fe3b480ff04d237e46f08ba71b9616942bb849103920cd4185881c81ff1da467e8d13109a2e2c68f833b0922072407f43379bae1da42d58db51b8633bc5d0833b061609a40e494d082df351c2e78a6d10d634d41d9888f038e05bc5ca8ce9008a0cda0b7c7690b5634dc24888cb10ea2e4c673880b008a05ba2e7cd351a7a1da42d58d370922173c085886d119712443b483970afa22dc5c78d4b0392511a45bc5ab0ed20cec3628fc32909173e2e780710b561da4248809910db35245c98d6b06761b140e48577290902662488f0d10fe15f404c486b9836308460f8133185229b46128c230676124478688398ed216ac3629484906f1a64042837f0de11a76174869d052d15761a08750849315741244835a8a20804aac889e886710cc0f248318cf6180487c43dd872631e42ff83dd19091f5e33d900087570f243408d83020e177464783ab0fad0f762fb85f50be60f7477c482f9d2611ec8a0481388423a64204480f893e12b406747ed8e3e4f4c33f87570e2e0bc414647d79fa23e4a34bc47d0d2d1f2e03f83c72a5e35340f247c9a812198413d95968f8f1d8c15e86d88f87009400c903e8f83095c708834f03ed000e00182f929ed1ef61c88cb48f771a0c4954023804641fc00a91ce8047008c00c90288f4f179ca2040a98152207a3d2c275047a54a411d47a38b7254623d0c4c90f3b13141e4952f0b6a16247e881e48f2746d40ff81d68e830b4c09f816a8e571caca5484dc897b012c25e473f839220e2207c317081d1c6624a8ea88e0316a429881c909160ee440c885b0a451bce2da849d03c91b8e2a286f28dbf150436a466f9ef619ba367c36d06f20972351c11d26491a56305927e8cdf008c7664091a842)))) (q (q (ReplayFast.packedGroup 6 0x85437a87b30d6a08a41c9838d071e0e440fc80fd04aa3cdc11d837b0d9a0c248cc8163018a543c3c783d1233d031655d8a55157e2aa417180c4817b0bb4142817f0cee19042a0838f071a538437a81b7193e1a1c1c9800f0036079405e810b0256086c024821c84371d842cf86410bf218a4176828704360c2418c8717057e2a2c4448964857f1ad415f42e394aa0cd455f42bf89220e4c1c8856f144e1dac2c182bf0e5e0d64463887d143e0e4c1c6838f0722543c1e780b884370a140e9821b04ae0bea15fc583057e23cc4ae807b11410afe187872f117a50f4a018a2a84370cb43b0859f0d6a17e43148eed0cc216d436c8343057a086c04382bf151623ec4f889931506292c0568814857f255c2488585057e01ec4508ab1159e14b41fd42bf921e23cc4818911062a0312143c5f90bea17ac4b0828700f623da0dbc393064a16540e981e5017a04940db958500a64fec10d41b78016120c0db825b01a905fe1c9838d0bf20e3c2fa8391050a19dc31482ed0036193c10e817f05c61ac42c8854129c2140c15f8451024a025402942e385da087419b838d0bf20e4440f86f10dee305c02987c70bbe19340e98095065505fe17685f5043a107419b838d0bf20e3c1c8914b03a60c6c15f86b1103e1bdc60b80530bbe14a43268d6d0f4e283400781310bea17e43588393071a0e3c1c882e3142e075c010817f05de4dac9ba8cbb22bd0bbe1c9838f09a64e341e893a482ff135c1c9838d05de182c0bf937885df0e4c1c6838f02fe4d9a171c38d071e0b8c8e8860b23990b8e1718393071e0e4417791dd23ce478c88c925d08ba2a32177c393071e0e441e883d9235a3c448ec91db004a019c2688ef112d62a8c2a7855101450b8e1c6838f23aa477c1e891ec857f0e4c007838d00160e442c885410a061144095804901350a1e4b088a114ed060e2fc86d90de1006e0c1831d00360bb414283372296074a00dc20b0036003c17785c50a8a15241c8838d057e18fc005805705c60a1c080877b01410b8e17785490a8a006c02b820b0a82060c18e8391071a0afc1eb8a0d05c6015c2c642e385c613d40f983da85df060c177829a8b1b07d41edc9af071a0e3c2e583db119a42021edc043008a236a1ebc72514190bbe177801b071a0e4c2c9838f07e60e4415f820b0df21d741eb87311ec619dc776837f0dea1ad45068a17142228ac4c28533092215f42f143d785de1d742cf801b071a0e4c2c9838f07e60e4415f820b001e1bbc40f86f70d6a04bc1718a0d142e28445158a051e1a14cc248857d06760fea177c01b0c7e0e441c682bf03ca166c1c98593041616341c783f3001602841c9838d141a285c50889cd12ae287c2998491072e020c76a940f21ce153c655418380360e441c682bf04160e4c0c185930e7a165c17781e50b1a1ccc38342ef8b2e006c1c8838d057e0e4c0c185930e7a1b5c1c783f304160f5c02a82870cee1cc4177934b26fe0be450442ef8b2e060c36b801b071e0e341f983d700aa0a1c33b873105de1bd43b086910dda082c1ed834b0cc216d43868a1e87af060c00d8391071a0afc1c985930e7a1b5c376820b071e4a9c34d83d710a11a6e1c6838f0d36182c83e469b840a26ba177c01b071a060c36b86ed04160e3c17782e30dd21d122cbc01b07220e3415f83930306164c39e86d7071e003c105881f0dee15ec09782e303ea0f6c50b89af0f2642022c9c69b0b26140215fc597057d1d1617782e30e891cf600d820b0e4a1bb236bc2ed050a360419b86f50d22095c36b81f68c7f0a0431f86768e4b285c1cb8a1087b7006c10586ed03061cf40f287250e8a4f743b0870e87af0e341c783d707b64be23a2c1f5071a0e3c2bd85cb135d1c960c1873d03ca1bb4105801b0e4a1d141c983910e1a15bc50f47458bf21d7438e85b50cc11cf637681830416006c2c68a1f0e1a1ccc03b86ee8e1b0e4c1c6838f07221c32392c6ed0036060c1058653071a0e3c38793dd0dd315ec374470f8bf21b62386d50f07a202e2376c01b071e0e340c183f30416283236bc2e3050a1a4415e833683071b5c0c185450a82175c2ef801b04160e4c1c68391141a285c37682850cee18f43988a110ace0e5c383d50f143d1bb600d85490416249c2a28a0d0dda0e341c78057135e011442886e90e0e07cc13d834b0d211c1e007946105911ba649389af008a286c007838d071e056450281f5027e233481d46d78306082c00d800f0b8a15142a485410bbe0e4c1c686f12a120bb4171863d00ae07d40ac8a0d1436285c4938a11140a26bc1cb813f0f2640d20c1c20b0036003c2e285490a82177c37386d70d9a060c19486e88307003c0ac86d70016177ca84863f0c7a175c05081830dd31d5c3a2418387260e4439c856703051b5e00585df2a1218fc31e8393071a1b5c3a283290142273450b81d7045e21ec504418382c60e3c0c19199212e45fc01b951a8daf0e4c2ef83910bae17e4a7e469d8ce6074a1fdc7692909006e00d820b86461a7200dc01b012e01fc2fd800d03aa082c2e286f501120794097876107f61b640a8834d05850fee04b800d0b8a1bd403f81e5011204c43b083290b3e04bc37b8687021645b41fd83f3142a28a450589830ed207140398a0f0c7a113c2e7c4771ee50fee03f81e522da17dc1da945d0c7a53bc1fd874706e2) (ReplayFast.packedGroup 6 0x19dc3278f3703ee0874a8c815b00a603f40458095273a04cc084418b877202bc8b441838772122c22f417f827604fc65741638ca63ddc0fb4099850a0bb46c086f50c020262039c00b050a19dc176863b02c601cc2948d8101321bd20b1c28505da3a3460b80998cf20172039c2850cee190431d800b0c520bb400d80990d0e01cc0bf86b10cf21bd42ef93dd02c6060c6fa8ddf174a37546f88c370ed60c5439781c90922231c43e85ab0b5237dc3288de882ff0bb4349805c818b37d46ef8ca11baa37dc2c185b309220fea039c0990d0e0a1433b86410c7618a4176801b09961ac41d688310cf219f49ee86f50bbe175c0628163053601ca0b6c1f70429058e192818f034501ce0b181c70996060c0398ba317562e845d3876b01ba12441cb88c3118e21f4430851309b101ce2658133021e01cc0b688891bc905b64448e071bb6309c7bb839702b6325c8c14073821e071c26581830ed205b46f28ddb1bfa16ac039416d8ed21d2c08784cb0266037445088c3297221842b584e109ba05b40c584290b561cfa0b6cde3096a37820b1c4cb030630e40b18f77187e1da42d58c35187a30cc5b28c3109220c3c7d1873e82c730e461786c5187e19440bf85670631034e28a9186818b0bb404c801b050a19dc31d84cb0d6219e437a85d70bbe4f7433e88310c820eb4062832d03a6085419280d303ee19540bf85670329034e2658285065a074c1928133078e175c3b2837b065605b4069810f172e0cfc5d640d3987e0cd419f8c2c818b0bb404c801b050a19dc31d84cb0d6219e437a85d70bbe4f7433e88310c82058c2b583c71eee031419281a301a60d6c17740c580360a1433b863b0132132c358867905da058c1e388310dea175c2ef867d27ba15ac3208629018a0bbc052835906b506560ca831886b708746b6823a86b3132c099836d058e0874171851b23c10cae5a484f485df1e9c5928660818b132c09982ef07fe24dc209841908e6001c0b68113065630fc0629403119e210c61a80bd18650cae0e3832a85c7132c0c1808705c60cae087821b174d0b8e2658183187e30e417181b6831f024c029821c82c70bb404c801b050a19dc31d84cb0d6219e437a85d70bbe4f7433e88310c820eb40b187650ca20db40bf8567032a0bb437a85df0bae159c18c818f03450c6661a8c3b2af230ca0cac4cb031204cc8d2810f17462ea4abc8ba082ff15ac20941638bae177c14286770c8218ec26583ad0ad6058a0b6d1e10c1647ba0b1c629043a00ec177816d02c606546ff8ddd096a0e5c9bd416385de05b40ca8e0281330a1433b86410c76002c31482ed0036207c37886f7193e1ad42ef85d7075a017433f86810d921b2c2b5821d0076026419281d3065a058c0bf82ef8aea15fc2be8e6a82ff05b40bf819585de2e9c5d48ba1096a065410d42ef839209a42e184912806375c6da8dd911a212d409f955284d31da40db94850b4a37e20bfce070ed62eb47018dff1bba37040e48491027e298a0b6cde71bca378c2d286fb2806233c46894b910161cb41ad8de1174636dc09f816c82c7377c19281d3065a18a40b1826902fe024c0d1426984d239fc73d8e8117ae1dac2d281c9290909a66fb85ab036e500c0e4835f119e2f645ee94b90df61cb20b1c5770b063a0a0a4c1c503922dfa04cc2850cee19042ef85d70ad6087401d863b075a29b4099814901320dec1a3832d02c630fc61c85ab036e500c468880b186612446218b6b14ca2fda04cc13304d23c3461f8c3901320b8e61a8491186509a61718b6f18aa317c6338c4d039209a20a4c2850cee08740a4832d070a085479b80fd00a50b8e171832f066a385a171ce2f0676382a0a4c2850cee177c2eb856b0292063c6878f3705f5086e5d18ba104d22eb20c7c38527ea08520a4c64114da0ecc3208285043a00ec0a4821b1bca063c5d1421b838e086c0db8e031c0e2cf42d0876b062a1c6210dc491043505266fe8dbd174e0c541698148817b124405e421b9bba2cdc24a81b6831737fc6e58c39174e375c37e810f031506de2d583fa831f0c54087818f0f8a37841b08db68307060c0db857f0b0231620dbc18318aa161c73341838afa160c2c28c6482ff124424a8b4e82c707140e48f0d16fd03162d585b3194502f61cb842c80bb3b042ff400b850a19dc176801b072217d42fc839302fe190402e86b1103e1bc437b8c17050e177c2eb8529030615a4007812f1b4a1ad4007812f0bea17e43588393071a29b417780bd1e1a28ac007800b02c603141fd8a0d09222842062c32d066a0d041bd898a817b003c0058a6914fa2a8c5528a9d1302124437d85e280bb0a1433b817f0c820e341c782ed0036132c2a094e1193e1bd40db80bd0ae6175427e8589050e0b8c02e82c105f5017617686f505de1ad43438629018a0cb4515876902c6500c46788d52972255c06e8ab114ee2a2c55d84910a5a01720b1c5a50b66267a062cbff05da1bd43d986b50d0e08a41c9838d071e0e440fc838503a60dec10e830900a603140b1821b2a1e02e401093cb0f1e1f843868827158e0c6401b8785080620b218cc38f07220e8492742ef869a085416081bc85c70bb42a086f5050e1c3a15fc4ed26550a1e17686cd0ca607dc17d421b8d0e0bb437a838f0722085410e8049043635b41c284850ec6095c330421b85da)) (q (ReplayFast.packedGroup 6 0xd2418b89f903a506564a386010e621924253867b032a14a40d087d70eba079403f85fe8343065441882930216251c30087310c9219ec354862903422a642ff41a1894e14a42c581e50ac616e437985cd0b8e19ec34386f90a6614dc0d087271186231446388610f22311426f839508a201c443781b7299653b45ca8b81179e2b94057826b01cd06de4b685fe83430ba472c8aaf28523a320cac10b0c021cc433d86870df217fc0c7ca99155e276c189857f0e55060e022817f88da4204100906682df0af415c81d282d3424c119914882c71b347bb415385fe0f1a0a4c8270ef9036e17382ca81a717642e7406980d203b4a8540c78cf617dc03f945d08a6114439885e70d5225cc37a40bd80c6088a04cc0cf287e0342045c3930341021e00b9448810307fc10291bc80e74614069918e80bb01748c6923f09a6495a02ec0db230e135c91d400b80360bb414286770c52002c03980990bae14a42a085490a8a022c37886b5018e02042d5816303c20f1c05e805d0caa07bc12b8259190a03140e080870292054c5d98bcd17862dfc17783b9028a056e46888650a4d054e15a817f1c2a32bc706834109160ee40db92490e464932043c08703a5036e26a84d12305021e2bf80c503820c242d580872806233c46894b910ca1cb437e8c970a4e0a6c6e340c5837e056a043c29b1099017605e816303c20bb437880c7010216ac3b482870d6a02642a285490a8214a42eb8629050a036c5a586cb02a60af402e81d30c723ccc04380c50afe060c0b4833f066a34bc6c58d8d1b1212440b7831b010630aa0b4c57f010e00ec2d5940307f6233c46894b92802202c39686fb0dfa063c6e28de3063636bc1718c9d027605a20c7c4911b8634d418d8c3305c6020c4374183972e0cfc10d40c58b56363c3b4833f280623540c18261056e02940e080c48307357c6ad85830ba102f604c854502c60f1c0f082ed0de2031c04085ab050e1ad42a485410c520a140c1866101b62d2c36582bd00ba18e405e80a51a8a365419f8261056d02f62d585d70f4e07041ff8df5017a500c1a0833f192902f646788431bb637942be80bc830707840f78dbf056a2eaa0b1c2ed05f5020617686f1050e381c17686f1050e02642a48bad05da1bc40638287013215046fb81c90ed60bb437882870d6a02642a285290bae177c314857f1a8e377418980810caa37bc2d483b909161cfc40c94b91096216c39681830a421be41ff84b3096a159c701408185da1bc414382850c52351c18980990a8a37742eb81f90cc2365c13080db05421b2c02e86030c723ccc10a8de7007607845a582bd0922074c0408ca90382058c060835706622cf46e9807d0636199461f4081872e12440e4876b0b5a04ec0b79211244e020488b416383820294060824f167a1fec0d680e881b707dc19b40c7850e37fc0638dfc81af04d40de40c7813214a42a085490a8a2e9c35a828501ae036c6f882850132150406b81c90d6a14a42eb85df0c5215fc69e831304c2058c2e185b304d2328c063872d28fe1d3a063c6f90dfa031c6e54163813215146eb81c90ed21ad4294828505da500ca4288d70922390c6f082d30c7236f4365805c81b707243b48df10afe375c6c886551bd616bc245948481af0bb4196833b067e074c6de8b491b21031e6d78d830ad5022e1428677001602642a285490a82175c03982ed0036180437386b110620cdc33e81630116031c5d386290d0e37fc300864f1bfa07243b485290afe34f46eb8313061e22f4463943d01b637ac32a818f1b2237e419f85a50df61d4a063c01b05da002c03982850cee02642a085490a8a1b9c30083370116175c41886b102c60f1c0f0867d0d0e14a42ef8629018e19540f7825704b2074c184819505e60c0c70381c90ed615fc1878ddd118e37bc2d480d68607074c18482b51b6a36fc3b481c90afe0c3c46380db1b710ad6362833b05a604fc177880d05690bce1798303175e2f24177947f061d0c0e2d58303117a0c3c5dc8be105de159c46983ff109e060c5e9430f8afe1cba181c5ab287a212c1778bb1176e0ee4245856707fe117a179cbe317d237745ea85670afe1cbc2d483b909160ffc20f88bc85df1b14181419583a60c242ba84b5032a381c3b482ef17922ee45e986c507724e3a177c2ef1bb61c046f642ef826a04ec09f81c1196506562d084b50aea1dac1f488bd1186231ca5c943d10c213641778ddd05e621f439f8fcd07722f52063c64f03c214a4314866103ee063c0638575096a16840a981950ed60fa445e88c3118e50f443084d905de3774179887d010e14ec7f442f3879a0f649c542ef8b421bec360874c832b12d42ba8ddb1c0e2eac3b481c905de0df40998d2503290bbe6ca8d45043e37420cac2f323ce0f548ed41538612074c1a181531a8a0c2c6e8415386260c3c69940c7818e38041898d3e818f380429486290ed615fc39788bd29721fdc6ec8ba91b26380c69f81c9067e09842d5881b049e12640528b3b0f4e110c07e408b850a175c33b860110621ac40b1867d0c9e022c0f78661031e37c40a980c71be5054e6fa83131a75031e6fb8df50b420a1433b86870c521bec1f488bd287a176c3a9832d067e0b1c6468153018d063e2eb85df2a61031e14286770c021ac433085fb069a063c0638010831f175c0df408b850a) (q (ReplayFast.packedGroup 6 0x1dc440c40e38f720d043ef40e18c5e18c456140dd951e265454b852d0bc502d69f885fb0e2e1b641a18097082a1c5485385f70c9e00340ab854903aa002417e8379016a19dc25084af018f033c3e440b580fe0754193940904ba16d423781e48127160c2c28974810b1dbc3b68ac0804707542e58023040a07fc996402383aa02d4840400f8cf61a1c37c86290e6220c430086a905d2003c18f818f0046190414081d3065a031c06e83490fae0d1c20780e10b6a128463785ff052a08ec7f981d500fe01c40f282ff0a921b9ca30816d025a015c1e38093010a28bc4da8a6b125e04fc3d54085821e03ac46780e31376021454c8a37127203fc483410f83aa271c52186eb122903ae3a985db0b56266a071d4b9108608dc43f8a8881c3003c011860110620c7c33d87310d520ba414081d301ba0d24063866081bb1cc433d82a6818f0d4c1a28716816b233442840598b7239e2023c3430589008e39886010c8e063c418800f063e19ec35482e90c521a1c37c81650dea4f74a4d85e70bae14a412b8023018e011c2218e6901c601647ca80dc80b339a40fc805901c204dc0e480450436065413a810f0b52122c05a80eb16b1043e62e82611ced03ae0e485a9016a31b46d68581021e02c4075427598d23a3c130c7bf213e21ca0cacb5718c63a1473e8e7509321dac0ca421b808a1894826413783f2016410d8499026e2dbc5ed8bdd17ae2f343b781958b52028a09bc499039604dc5f28bdf032a2f4209bc04309321894695908d112a204430783e081c339a4070821b17862f245e28bc71782072c13040e384fe03f40e9806d06aa0352070cf8f01c5011e418867b0c021cc435482e9001e0c7c02385e70bbe038422883490709038e0e48e6904ea038c1aa8f91058a04da071c0e31ca62d3c7288e4d1caa36a4665876f0b0e0a1a071c581021e038c5a98e571cbe393c6d58ccf0ed60a1e19e813b0b61038e3b780e316622d34583848d067a02cc5a881c90b5204ec45340e384e20b5c01f8cc90936038a13acaf318a2312c6278c53189a098624d81958b52098206ec29901ba2c646868d091a16341c2c3827481bb065414384990ed6037405188c511221a9469085a91a2d065658e8b1b032a2c7a14ccc0f18162bac6088c13182a16a424581cb01690a1e68e8d231a3234a42c082758b521a9a10dcae515a22b8456e819515cd031e30087310cf6191c063871b081a0386418800f063e19ec30087310d520ba414a8e4b0435031e12b867b0c021cc4354883105d2059437a852929364f74323818f001e0c7c314834905320e140e9827f1c820164637829503aa031c08582c528c211eca0980e10dd609a421388df125103864d888e51382246c16980e084d31bac49f42578cf61cc4007871704ae0dc485342578cf620c430087310d520ba4007864702ca1bd42ef85d70e2e1f5c39b844329c6392c2b441658e6218043238831001e0c7c33d86a90dce09a40b288310cf6180439886a905d2003c32386e704ea09a418f81d30eb61c5c3eb856104ad09d621a843f03ca158c3ac87d681030d74040870a84d3003c13a832684c314ac05a41a7834e237c0a28928846f15fc39340b58ed615fc05a418f9062003c18f867b0c021cc435482e907220e341c9821b04ae0a0411b8647031e09843d986f484c3177c2f3845084af0ba433d81d3081e0d243eb86d90dea177c8b8421b8e361c5c2db85690bbe557a10cc60d254d063e2c585690bb2114205ac81b29721c9a011c3530169003e33d8731128e008c1c88393001e08642df818f0e3655242b4418f801e251c0118391072608641aa86010e62192433d86a910620ba40c742198fae162ca0e400f8cf6180439886a90c92008c007883105d2086c10c82570e2e0d3c36682c684af0c5c1a184f506ca52da10dc7310cf605740ab854904361c5c339840e84371b34a9042198432086a119c54507e5086e01183930722251c10d858b0ad1086e30087310c9219ec354883105d2095a10cc6010e6219ec354883105d2175c3ae86d90de901ce28c82b31471011e10c82948047251c02387d710621cc433d8717062e008c259821a808f008c4a386010e621924253841d0cf61aa441882e90466162c2db81e50a9215143738c6f0bfe19443af867328ba07541e482c5042a074ca30805706420a4c02389bd147224ec5358a9912da220c3d5810f131d011e03985170a324cbc9b68047272901ce259807304c21454a0c9037248a48e41028c5a84c340f490d925f248200642a942338c021cc432482e90465008e30087310c9219ec354883105d2008c12bc7d70467522c1a4818f862e1a72011c6010cf617fc03f81d5031e31bc26289470e6220c40118717062e086e17e81ef068a1982011c67b18de131430089470e621924253841d0d5220c417485b703ca15242a286e705f6015ca2e83c728c21d7c33981d30526008c10d90d50a3e422c98b93a70aa64dea10dd2152442490c91d8557207107be2c585b5287506de925925108ba44920d0c6c506d60bba0cac5a909161dac051418f928e18043988649094e19ec354883105d206540d0858b031e07942db8717062e0a520c7c6010e6219ec35488310d0e1be42948549036e0c842ff8a99031e24ec087896c836f20c433d86010e621aa40ca82e90529068617487d72916) (ReplayFast.packedGroup 6 0x6c3ab804a81570aac157928a809707541648a39015648dc02540ab83aa0b2451c804b011347dc156920880eb098c13889f50ca62aaa025c1d5253a47e4159927a80571d5c164401b803601d4015804b1566075416486c31471012e025802b15660d043dc86f9026a02aa023ca5d0d6e2962015c02b00ea006c02380890d82075416480dd01b6025c2fd800d14860ab41578a292946082c3508715098a031c440408980ea006c0ea80470592037406d85fb0e2e082c51486c100e9011e02587b9003617ec00681d50df204d4334815d02ae0b8402382c50e2e0cb41b6837101121cc411e80b5015706bc3ea80aa816b03ac52e408983aa006c006815d02ae01d451a861514521adc511402b80ea183c04480750096006c03f85fb03aa00ac16480b5078e0f2406e80db012e031c37182ff27ba1c543988471034e48c40f8922a81bb1adc35f8a4281b72b2c3628a3e816b0754164922901b6069c52186b727ba28fa015c08900ea006c2fd800d03aa19a40ae815705c2011c16287170e3a0db41b8854d02464bc40158a010d6e27f451a873126a608f411889c880570754991807f049a4554330848308de116c23d81e5269e05d40bb8067081647140159076811301d400d85fb001a02d406e866902ba055c4fa82e1008e1c5c528821f0112276a06ecab300fe07541648a390d72036c55683c7079211f417f40db83aa48a41599322818f0f1c2a280dc816b183c03ac07500364a7203ac04b0036003406d80e300ea031c178800d0bf613143dc81d50df20b2405a8a43146e28e40d3855d11aa1f5480181370a2e12d451d812302524cd209bc1d502524cfa03ac01b001a0a840ae81d500e9038e006801b03aa038c150815d00e903fe3db925081c7006c07192c70036036c2fd871d01c6003403f85fd01fe1edca3c4123878e151c06e40ff8036048a071c0db0036038c2fb9277003a009485f93eb2559038e025801b03aa1be494580ff266e093407192090cd2280207fc5fb0e3a006c00680db098a4b440ea928b0a9a012c3dc80090df244ec23a92bb01fe22743ea88d50aba290c16486691d4503fe52e940d01c5036e025800d01fe04dc0ad815d148628e4516882b034e036c501415b8bf604dc38e854d0e2e03fc265804b003600340ea86f9059204d40ab82e10a860b14553832d0f72038c0d78ab315961f4429788650a4a076c25c41378036003409b80c7818e057209bc2f101fe012c3dc801b03aa1be41648a430aba23543ea9003024604a6031931e8247075494540b58f7207541648a430aba23543ea8341244a06cc052824d016a27a207fc04b00360034150815d01fe2acc0a29208821f04a409040ff8df2038c09c81451276036c50c40b583aa0d1436782fc8097266c4d4801b03aa02d416489870d8a012c4cb920911be245c06d898281bb01fc27140b5803617ec00680090cd205740ab897f05c2011c38b898b043e25ec044c4eb0cb5012e4d4899b003617ec00681d509961314044804b0e3a267425a80b50592031ea398046816b266c00681d502ba261c362935f267e0aac92c40899352266c00d85fb001a1be438b8089012e011c0ae898706761b141d788cf11a252e440580b50d0e528c4c140b5808e261c4d3852b099617ec2fb80b50d620c5c64982951296042c0918741122d011e0ea80468113269c265899b0bf600342fb81d50d52269434486b7011202d43e7815c816b4d940ea93450592498c1558986811300340ea8157122e0b2446f9262809700342fd84cb098a266c29589a90ed216ac00d81d500121be4388898b066a031c4d286b707be233c46888d52802510ca26880b1306012c0ab89170592237c64882db24b213540b5404b8646132c03f823905ce042c091829712961a1c39881c7061a160443e819309c2121c0388429072a11644c8401b809602d49f880970bf61b6403f85fd001a006c1a5841502ae152406e85b503ca119ca3c800d0112055a06ec5fb0db202d400d834b22f61c7200dc04b016a4fc419384a10035012e9f880b5012e17ec36c804b0e3a0c7433084f52811012e2fd86d900960d2c330404b816a1c449f880970bf61b6435a81d50df2105409a804b01ba1ee409b8a5d12ee0ca4a0484eb09ea03ae4f2821f140103769f880b5018f082c4c1404b801a17ec36c93f1012e10540ab8135016a1c4410586b50df2062406e804b026202262a480970111012e0ea80091aaa012c06340dd81ba2acc4d48a5d152e29e42d68333077214b40d7852710ca1f4206ec0dd01fe03ac071898c81ff038c4cd40eb801a002429680e31316265419a83b902b61d4205ad3f1012e17ec36c86b500fe003437c87170e2a0d0c20a813502ae152405a86f3079203fcac3810f01ba05940758a75155e269c54a852d0772056c2ae4165929625b406e889b12be1574296815a81bb170406e40eb81fe01fc2fd871527e2003436c80970e2e0d0c20a81570a9202d437983c90d6a1be42c3810f01d603762e185ab0b5e037453540eba7e217ec38b87150db20d0c0068097082a055c2a480b500fe1bcc1e4810f0b0e071c07f8769026a1ad40ea86f901d604de1a0855d11aa1f540d980a50f9103ae4cd899501d62632087c0970bf617dc25282fd062e1bdc11983a50d6103fe2fd86d90e2e0d0c17e8317145103ae29683b90916))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc51982331521082e16c81d511de242435f862304e23fec9a18e6d26c503be24380ef094a082c5178a6f04671afc0cf420b84de0ee405d419f83aa067a077c1d50012105c0778a3104162a12077c1cb0b5214bc2ec848700fe1be40c482330e1215a425982370d7e28f40778a40846f14bcaaa85250b06216c56188a30f3508ce0ea8a3b156a082e35f819f8c46062e9a1931903fe03e207dc085090e1be44d889c313722704472852f0d7e16a40e580fb094a26dc07789c503121c244df4189853a15dca4b40fb936a053c1dc939481eb11bc00480d1095e1972079c46f001203ca06bc5d900360d5406b40f384a603d4068407385564bdc1009362805704d4039851f038e4c1c9c582011361006e01585e70036025c10586f481df160c3b7862b2a6e1cb2063c0c712fe02c447040c7816602bc47440a3a43e117488f40558bc2246a027c09701f5012e25784ab00a9006e00d875701de062406380a3005654bc2f3804b00360754164815b01e60baca0a804f0092067c0a28a2f11de08cc250818b146508ce5178a3f03aa28f410a862104ee4d0c8bc824d13d1067e0ea8987134a263407d89a10c4208dc9a140fb83aa0bea079c1d5059208cc079803b01f6261c4d282d50a5e095c4bf81e304c6067c9a189a10c4e12ac4c6425785aa07541a9825d0ca6097c4d08623033e08de155936281f700ec0ea8145147e14bc11b80fb13d20d4c12e86570ca609e45198a3d11de188c05780f881f700ec123825706121d7c0e9867501f6197424f805484af098c19e82d90eda071424387791c861e444578a710f3623bc2578a3c846f0b9c50140f383aa0b2411985e7282a0b9c9d880f3028a280a079c1d5130e25fc21381e325de08149a140ef8312031c015952f0bce012c00d85f703aa0024407819518f211bc12986530592033c0ad80f3095203bca0a82170762066c1bb823d0466095c0a2898d132a08dc4bd425783aa28cc51789cf046f0ee448c85ca846726c40a2897884171d5c00d41958012033425180d4831300ac00d80c7014654bc3ab855a818f006c00680c68147006c00681d50d6a028c0ae879702ad028e35a802b2a5e121c025801b0bf600340ea82c9032a12cc7918fa1098a1c24389818902b6147c28e850f04164a4437c82af14821dac4ac80a303e24ac2105c12526060ddca7241898d6a1b1c0ea82c90012261c51681891466195c25189e911de0334056911a8313261c19981d50416446c05981888417261c2d68009014a203c0d98a2f0fa214b41dc88650a45065635a81d5005654bc105804a831302bc4f488ef06a605ae13c825c8057012c2fd800d03aa00ac0ae816b03120f1c0ca854906c61b540ed861103f9086e2fd800d06c60754105c61103b507f62fd85490daa07540068363078e076c25b85f70a8651742fd800d06c600d4309930d271e4db49aa9383004a0aac9c48a2f146e019c1cb84b527a1076e44081db266a145c99f4195832a006a0edc5190a3e4cc20e3c2ad056625320c4c16b003601fc2a38188834f0754440895b096d065603f818883271a2445241898eba07920b5c04b0056056c006815d003601fc2fd85f703aa05ac04b81890eb2079437386df0a8a1314a2e83a3031e017410b81651375062604b815b001a05742fd85f703aa3a3423186f5078e1504440945d031e085c0b28189136a115c819418f83aa358a0c4c1d5042e05944d8891b136a25f415688a907a649020b5c04b0056056c006815d0bf6075436a8189031e085c4d889791386246c29786bf05aa48940c987b5114605ac370810b0d0e04844d641938b5a216c3098526831f17ec01586d50096056c006815d03aa063c91286092445063e2fd802b0daa012c0ad800d02ba111c01d81890056012c0ad800d02ba006c0c98195034e25341568987125228fc4d885ad0a620b6c382804d167e063a0d3c07f07da13ca0cac00d1f421cec1b94193805606240c9804b02b600340ae801b0bf617dc0ea83c700ae014c141821505ca0654914922f0a2a48b47d084c50e120dcc26586ab09ce48cc41a9180832b0ab45014193807617ec36a804b02b600340ae801b0bee075490d920f242e0ab44c38929147e26c42d6853105b61c1436e87b5243252b40c78283009a08541e382e528321aac90a87091f41063e4c381d5001223bc7ed89e906a6195c13b80cf04b906262fd802b0daa012c0ad800d02ba006c00481f902ca015c0c4818f2436483c90b82ad147e188c51e86510ca627a406a824d2239063e0fc800d02ba056c0b28057007617ec36a820103fa497c91782ad130e24a451f85310e0a531445686e50d0e280c090819307da1cec0c79244832705940fc807f0bf613cc2bd92451ea6063e28a925283130034015815d0096006c03f81d5031213cc0f288810b6e3e820c4c1d507da1cec440416583aa24fc0c4816482b7069c46f89168057006c00681d502b60b840ab802a831307fc49e416d92fe04ec490416583aa24fc9068203242d056e00d834f00fe17ec00681d505860b140ab87590d9a07940ba854706c6150c0bb83c7026f08e4075c235135a038e0ea80810bee517450585f70bf61abc0118a151446135c26986272749012e00d800d0096031e0ae81d5069e055c1708757058902d60ea80b50406081489f40b583aa451c0ff91528097) (ReplayFast.packedGroup 6 0x28e207dc34d106503be0778ac10c4a29ca077c6230c4e29ba074c5fb0da2271c4e188e5137a246c0a789b50d6e0104846402b8eae00aa073c93b125e04fc48e403f807e3f82070c5f70c9607a44e540bb938218bc4d5408380fa020c4a8407d80fa01e405d407d91ba01f44b140d1a0de184c84240bb810623e2049c1d521ae43340ff90168107079c04188e680f708fc03d8a94809307541418049042502164a8889b125901ee55789e3027e29d203ac5fb0ba500ee4de89ab137204fc4da402b80360d5400480ef01a2006c0748075012e00ac560810f06ee0dfc01d89e1047a08ec31480710ae100ee03a809700562b04087801b06aa03bc03d8a87007612947f28a7301ce39bc0a7407b80fa18bc2b8402b821e072c03a8097010a006c1aa80ef06ee0dfc2f3848700fe003400480bb112a22440d680e1083a05cc052846f09620494015852f1f421bfc384823d013e068c049819e805701d408780bb112a06b40708173014a049400d80f508de107444881cb012e02141aa80ef00560ddc1bf952f0bce121c004807b01f601c404f81ab04522a440d285a9031103ee20e81cb00fe17dc0cd823b0e9203ec2c1819f90ee16a44eb8a9100fa06aa092c37706fe2aac0d5807100fa08ec4ed407b80fe14bc29e8535155624ec54c81ab0a0a01c403d807d024a08ec4a841739f22006a079c00d02e6056416e812e81c302ec087807500360d54077837706fe00ec07089d5150a08f411d862900e215c4074c0a51f21038644a81ad1116212c243849d094a19749d880a501c2039c07989bc81cf07540cf40e186ee0dfc13780e701d201c4021823b13a500ee44694b9112a06b4087801b06aa03bc015807506ee121c03f81d50df209ac070849d094a19749d880a501ce03a403880790076085c0d1894f0086257a079c9b9041a26d2070c22900fe17dc0048a85013e192c3a48a890c5a0c4c439872d12c615e47438a808177043c00d835501de00ac03a837706fe01fc05d8aab1fca1a94310862914d608f43a484a513b6038453f40bb821e006c1aa85d901de00ac03a837706fe179c29780f30176069c11e823b0c52101c3528a84834f277c4ea8fe5094a18844e940bb86ee121c03f826b01763f943528d750c4218a43a48a89094a29d205dc48703aa2a1424e84a50cba2a4453793b10772029405d89c1033f0bac029821681e7043c03a8097010a006c1aa80ef00560ddc1bf848700fe17dc0ea80090df2107407981a7045209ac03e819f013e192c46287490f22038407386a521ae0294126825d13f5069e20e837706fe01fc0d286a50c5618a411e874913c506961bb837f0bee277c55a87730479067e20e807f0bee0024114807d013e192c3a480e10d4a4334561822d0b061cb2079c41d039654bc243807f0bf600342fb80090a9a16842bb84c9297621dc423819f045201f404f864b125a1d2407980e1072a10c20cfc07f033e18a411e874913be18ac4f1419f8aee179c243807f0d4a277c11d8071086210bc1ca84010a022a4454f849f072e29ba087c075012e021400d83550bb203bc015837706fe179c24385f70df22404484890b0a5e043c473823d047618a4203864711f21c2448285a10aee067c44a89d9110a199c1b388e90c424ec432b8931014a06220cfc097121614bc042848710fa268c1af88d905c20bac10588e4821f025c485890906ee121c03f85f7045209b4087890d0e9218a4325866b093a1294445865d11fa23d442593b1014a0832087c62d062635d444694b90e5221cc34488dd11d6043c47f40ef895e03ba015c01b001200ac068c4a10ca603447c840f380fa2114079418b9202239c47e88f5027f0ee4496402b8d0e01d404b82cf06ee0dfca9784870bf600340c587090e62132411e802b1202242448588e70a5e09b406b862311ca0b7c17588ef02b22364078c13f034d035e68186e48057062c3988709003603c4343807506ee0dfc11e800d0bf6132404b801b06aa54bc0cf80d705ba0b9c172815912de3074052802a81af0ddc1bf823d033e025c167801b034a288c119819f059e025c511852f010a08dc35f86e1115e272c06b8a0684af29242528a46846f176400689b105d6046a119c2331441069651081d5059204d417082df06ee0dfc11e8097059e09cc0d28a23046714bc31182330dc906964b7809706fe121c0ea89c3137e246c29785a1046e06947f0849d014a566211bc1cb012e02142438949008219744dc89b5276212940528189136d08ce3ba8fe4833f072c2438aab14a2276c139830b1432025c55682cf05ba0b9451c89bd065e188c9ff418b80ea025c2ec801b06aa17ec00685f70d560b74173811a805700340ac802b138626c448d86bf027e12da015c1d503b605940158073147e067c51e40ef894603bc05f865c81f717dc3258ac3121a2a2407d89e280eb006c03a8f9081f701f4317892d01e7442c28a910281df0754251816b0cb9035e19788be80eb179c37a80d703aa006c1aa82c52a5e121c052846f01e608540e9830901ea194c05f80ef14722ab44de8aab12020b5403a8623033e072c11940ef810a075407d80ef147e2b04485946b031508ce9ff80f90552248a101c791109e22440738461084a1a920c5c1d503164a2c0e5827105a2080410192f70d5a0a94aa7418b83aa062a077c4870416)) (q (ReplayFast.packedGroup 6 0x150c075403b803600ec09083c70036008c63c807900fa00ac03f804b03ca02842a5809b02ee03aa050c07d005601fc02581e5003617ec00685f70a86141c0ac83b107ea07bc38e407d805601fc02581e50046006c2fd800d001213141b184e509ce150463c807902b2046c1fa937106da0d4432d80db0e2e0f8c3a4866109d618f405094c700fa42fa05dc3550a921b3408d40818746063c0908217141628544d68925236a075c04081830402134c26b93a4813b17ec00d83f500964dc438e81bb005601fc0f285fd001a3f4423a947880e7036c2a4823503aa07f45568a3914d626f43d5862700e64d0a04dc02b00fe012c0f285430a9208e4011801b00f2286410d81fc812b122465540458bf61b5449280451431024e0048253296102162ba8a6281071a64492407b879200340ac8d4d0a92150c0bb8175026d01e60ea943480a31ad42a480dd01b5012e00d85fb0b7216fc049871500770d1c8bd402380460ddc1b7802b003601fca86809303ca05e40de4023812e0ddc1bf836f0056006c006803b2a1a024c08d82dd05be012c02b80230eee040402880758dd62394215891a80a3288c4d68a0b0c4e4132011c01b06ee5434049804b06de003408d82df05ba015c1e389ad1416168c011404b80fe0ddc00d836f001a5434049811b05ba00ac0f2803b05be06fc1bf8e3300960fdc02880bf01da08ec50389cb043e279a025c00d0a7e04bc1bb85f703aa0ed41f8844b1e8224944d689550d320202022c0f1140500ee1bf802b0cee00ec1bb809706de00ac00d807f0bf600340228749027e16fca86947b034606fc1fa81e502361c6c273807501e63f4429f84f70f0e0b742b48937012a012a022c37706de006c006804505be5434049811a808b00ec1bb807f008a0a44a3d4045812e1a1c01d837706fe08f42fd85f70d561abc03c83c900f6015c04180ef1332025c167809b013a02143728aab14de2a444a088ab008a122c3f48116813b14bc29c8a6a81370f245568a731286049c0229084810b284c167848d01ad020e04b82cf123626e44d589c31382053c246826d0a7a035a03dc02b0a7e0fcc27f877a80f317dc2fd80970d5e0dfc015801b00fe16f40f283811fa214fc04e804b935a015c0ea86eb01a207540fd88cd033100ee1bb837f047a025c015801b00fe17ec2fb81d5001200ec03d82dd010616f40f2804b027e1d2435783810a7e015c04e8677013603a4375845900fa4052025c08300f60b7401d802b00361be4025865100fe16f40f280790a7e0ddc3a4852906fe08f404b82cf1396288c4aa89ad144a285451083110c46021203cc37700fe1d241bf823d00ae19dc03c809d8182550a025c02b00fe006c04185bd03ca01ec16e803b06ee0dfc11e809706de17ec2fb80090d5e14fc0de81bf00ae01d40608677013611ec025807d2176027437580bb136d027680881f12031020e03d82dd06ee0dfc11e809706de00ac00d807f0bf617dc004950d01061aac3578093037e0e0433b8f730e12106c32e844f017e027c07040938bf616e42df871c8107006c1bb807b05ba00ec1bf823d005601fc3a4813f1f2219dc04140858b02064a041c65d017e014403cc0090136272c4aa89ad1442289447580790c5a024a03dc37706de006c2fd807b06de006c006811a80770ddc00d836f0bf600ec03dc5b90b7e0bf438e403b803600ac006803b00f60b7c0ac836f03aa0704076821680f70dfc07e80bf01824f1a01dc00d05ca04ac16f81590bf6025c36a81f906ee0dfc11e836f0056006c0ea8009013600ec2de81c1009601f41fa80db21c6433c86c90ab21460aac2f4404b80fe030a01dc00906ee0dfc11e809b06de00ac00d807f0076115420d8563037900ee1e4800906ee0dfc11e809b0bf6025c36a801b03aa01f41fa80db21b2184c87a402b803601fc00680090bb200ac08784a1094e12bc25580e7009601ec1b78377027e0a7c3a4809f024a01f401d8365023500ee029952f03aa00ec375900f29ba403203dc10f0cea1284015801b010601ec39a818880f7020c343810f095e12ac07384a700121284015952f003617ec37c8717068e561c853809d00fa0214124807a8107043c33a84af0956012c029945b01ce129c2fb83b10012128420b802b0bce176400d807f0bfa17ec00680830e2e1c541a394a32b0e51e4095850a810712bc25584a70bee0ec4250952f00fe003400484eb0e920fbc04f83090652020c01d812b00fa021416b84bb0cca43c450a404b821e039c25384af0056006c03f8173033e06942758749065201f42538009095e027c25584a12a5e17ec0ea82fb103e012c01d86d101ba036c8839019040a433a0d2c19f02e6043c25584af094e1284015952f003617ec0048717068e528cac390a7013a01f49e790b2833f05cc0878009094e128420b802b0bb201fc2fe85fb001a07540cf871528f215a417d84db0096551a0cfc173021e19d4015801b0e6a12840c4ce4703a505ce073810f095612bc25384a1005654bc03f85fb03aa00241bf8377012e0b84175823d0da2036c04f803b027e1d24092807d219e43641009106827f0ddc1b78d7081cf19c4087408381ce24d203ec07d01062752092c07f0bf6068c39a831b0e2d043e01585d90036196c32c846f2a3103760ea834d27b1036e06e80db1559037606e8ab30d72) (q (ReplayFast.packedGroup 6 0x42e1f383c681c306ec2de83c881430bac7cd404d81c202840f081370216039c30280392572133c30192dd009a33447198edf210e0b34828414b83ee0f0cab48371058d0386070804d8072013495a4133804e4e12070c0e1009b0284719804d0265038605081e1026e039c30286030072052c0af816902f244bc95e802f00c61824a8d9087257642cc823816b0eae4ac4460843d2aca03820b4c0e70c0645420afc0e70c0600e495b80a103c204dc08180e70c0600e40bc92bd0c124aec417816b2561052e05081e1026e040c01c91fc818b17cc8b693a11c661b6440f876301890286050860d02950286050803924fd028666880e7026e052c0859341014205361669040814302840aa414ba50a060c07386050072052c95a814d27f2042c26a8121078e0b341d4821719e607fc826414b80724ad415580e70296502c08585e903f207fc0c7813501ce0f1c16683e70301052e2f688010f620aac01a813501ce18142f9816902be207c0a58519078e0b340c282e10daa4b620b4c1690bda1ffc9eb80e70312005c11881d903f2063e5ad904c831305a415582311d41060e073860525ae039c3028a4482d3039c30181690c1a4a1a0b4cea701cd04ce6688133027f1ebc960413381ce180c0998e9725a904ce033818302f2005c09981f124c104ce073809f859a414a026c3c901ce18142f982cd078e0f9c026865703261b62026c0e7074e001c0fb81f32ad20a840fc804d04fa18dc88b809f002e402a054c0e71bf645b427d8cd1020a04e48a68317063604cc0548c78826f04fc073860502d204dc7198cd103123b7c0109091031d06268a180210306039c3018189033e00bc89b418980423de40c491430305062644f80e70c0617ccaba92d509aa1a34a2886db0c3a4b7c0c486d4830708c40c1413782d200840738603007204dc0cc8d53256d0666073860300724e641188ea105423cdca6b806322d504de0738603007206640d293971c721d5c9238e1104b245940318136834b039c30180390c124e420ccc60310aa1f749d981990462008477482a11e6e535c0318e4883331d5c708824704b202f48974169807205a48cc41798462000c6a9416b8eae384412380e90fd61fc49eb88790fda0dd430e868a82d3039c301817923d605a4033860923e604f48c5815502d505e60b48067046205e40c1d4ff29ad05e600b816b81ce0b34811416999a2466a09fc039027e46dc1e4813f237a00e48db8cd12372120488a806502d2053c8134169807246dc16680e6827f00e4ac9813f01ce180c943413f81ce18140908565027e4a1471980e7250644a408382cd00ca47dc0aa9040827f04fc0738605251104fe2b284d520c6217444f813f296a527c347854d0e3e1ecc946413f89aa039c42e889f29921a3435d82cd078e4d0c10b83a90c3a33ca09bc02f033d039e0c1816b00c604dc0bc802f033218340738105027e05a4002819f24f90666002926883271b4415c86f682f3039c25980052635039e09b80050c1a49f40b480e7026a04240bc800502e505e60bc819308fa11cc0c1816b00c6039c09a81a5000a06ec0cc92a3034e201c3b3854d2a1e1ecc09c831d2299069e0c1816b00c600140d392af0536543c2b782f91dfe56b4a2941a782720bc48a6831d051e1ecc150854d073607da0ccc0050331069622d8192834318249b6419f804211fa0c9c00500720f2495040e7800a001c0bc819301ce066630492ac832700148fd418f800a3eb20c4c2a10bd1060e00280391c664a820becf0909020eea0bcc00500724a820b9c105254905ae002912c82d30014947415581e63ab43f0414f81e6021c3f041398be604e209fc005232d01de178854d00ed04e68b6875724aa01da09bc005254d04ae03383be824f15640f241258cf6390208dc3c90f0205c408bc5bd0225043e1a6953881ef03dc352410185820572079c205002e0772078c33f056d03be02f8440810b14ac04240ebaad6003a044c0ab011100b62d581a08033006401640e980ce088a073c13d0f1903862b185e481af0d341b440d1869a298200fc025003d031e2c586f28187041c2ee404d895a013466340ad871a0042050c0672501018621280610aa24f4204ec5b5237d026e1a8834b02a9020e1168e42810305a41178231212901f6029823480f700340aa898314062854492813900b901ce1558128809703bc0a74045818e265447e80ad13e500ee4c488f1015a27aa015c1d502d5008e0418954803701fc00685f703aa006c01580230096079403e803b0a9215142a0804528ba0d3416286e7010100ee015807f00960794011801b18f201e401d807b008a05d40be83f500e5011603e804b003601fc2fd800d02260564022407b80fa00ac03f804b03ca006c2fd800d0a8e3534089804587ea4dc404d847b29f900ee00d802318f201e403e802b00fe012c0f2800d00f6048401d85471a9a0274022407b8036008c63c807900fa00ac03f804b03ca17ec00685f700f6028439a950d052a1abc2a1811302b211ec1fa94fc814317ec00685f70d521aac2a1829506da046a01dc01b004631e403c807d005601fc02581e5007601ee03d809b87ea391c0de403b80fa012c00d807f0bf600ec04d87170e363e4423d8568813704841e3801b004631e403c807d005601fc02581e5001a0d1c9b8811b02ee) (ReplayFast.packedGroup 6 0x52ea016c5fb001a3cb200fc01f00360f24015c1fb0492075417c81c2803f007c00d829b0012293404d8417083600ac4f580a3010610dc21a802d04f9028e04d8009083600ac05a4083803601fc2fd800d0ad60d8c0f2402d84520f240048417086e12a421a84a5031602c4040402b8012026c20d841700360a6c526801f03aa1b3c3d289d1005a0034004801b05361e8c4c5807f0bf616dc1a9856b00560d8c478838703b202bc040402d80360a6c528800d0012026c20d87a3131607140ea86cf0f4a274412485fb14ba00b43b48341145a1b640ae81450d8a0bbc912921b11ae08ac15180828137006c14d8a4d003e01fc2fd800d0012026c4c580a30ada048c2db8a5114ba02e40168a2d0db205740a286c5036d02e6051807f003615b405ac5b70cc1028e006809b0bf61324069815d0146054400d829b149a294400685fb0992294c1e480b90772291c00f809b01a605741708009131607543668a5903721b3c25e84f5164a23c452b89b3015e02d431180f88373054400f801b05362934528800d0bf6132452983c901720ee4523854700fe19743b0822c82a3007c006809b0bf61324069815d05c2075433491230589026e00d829b149a09242fd80fd123e011404d80e1037229441a68a2d03c20aac0e381b68137006c14d80fd14a6007c48f8f9114ba29342fd81510792294436c8a2d01721b1489d845d258d007e00f80e50136198207ec01b00fe16e42b6409b801a075404d87ac81cb00347c8815681471984016c1d50d9e4ec427a8658803f007c00d829b00fe003400480e5096603f405188e31316079c529856d0b6e294452e813b0a621984043802d1459079e00685fb0a9a1322043c1d5010d05fe124801b05f2482a051c17f01ca12cc00f801b00fe17ec00681d509920f242b681fb0b6e198436793b10cb213d40f386130145079e0068009151e181c54b89350a6200b20bfc0e5003e006c03f817f0ada13e40f381fa82db05b44fa41e781ca03f400f82490036075417c92c9227a4a34126845d00aa021c4f9417f923e039207ec5fb001a341426440e5803e034e03e807380360a6c2b78a53008a0924069920b00e644f2069c0d32266070490040d38aa247fc039913080fb0114124801b05f2077c905913d266e009400b81d720aa0b3411e4045803615bc124829b03aa4cac7158a52803f007c03e801b00120f2420d807f0ad616dc2eb85d9082e198432c827b04f1007e0048417008a014c20d807f003601f42b585d9003e0a0c07e84430b6e3dca02ac8df0556056c5da4045803e006c004807d083601fc2b585b703aa186c330401f8036002403e841b00fe15ac2db841700ae007c0fe8660803f01d402b801b001201f4006841b00fe15ac2dc8157079216dc2a6824903aa034c072817f2a5240748208045003e1b3c9d8865909ea015499b826882ff092400d81d503ae41f48339035281a41fa069c00901a6106a03ec0090836105c00d829b00fe07542af823b03ca079c18384a9078a014c03e807504da168c0eb817f136509b600d829b148e09b4489423b89ce17ec006827f0e760f1400d823b03f604849e7423b8e760f1400d829b148e2934140823b07722942140c5fb001a09fe27284c484fb08fc4e8427987e610eca184275894e19620c1c009093e060a136c01b03b20e1c44c887b047e4f12135c01b045e08c443d87a91131098623e81fa84bb006c03f85b50ad9092620881d524f508f630981fa8477048400d829b03f6281a113c067044d08de3688d850db108ce836908904024172116c4ab03c9088e24f8300807311a401c416b89e204140b583b4843f006c3dd410d821a057210dc68109820e941e341ef83de13c4082858b0b6a51e2109c58b0b22130a105c1e50a82224a0fec4a919bd07ee94882f9257907be278810509850646277867d0981036618a857902ce03640c8412d820a04b20f4c4e9284d079e21c843283c3307436c41bf8d023d4a0bfc17f08da06fc102932c834f47ec017912c825b04c40d3812c81a716dc06941278abe049a0ecc43f086a07920ebd2af03a30be494741c185f201ca0dfc1ff08d9069e1738cd8834b08c4a4a8374809b017c9de804c833f08bc02f87e30f1638820ccc55105f2101417c85511d761b0c45a4193a55a063e30492a6831309dc9d6406d80da24dc0e6847b0b1603540da856a830b17dc2fa85f30da5060e709853f03c9060611887ee82d717cc262416989a212e44298efd1d6d057e00281d0826f006ca144109804a3a52035c00500d6367a077c77f0f1220ec414951281cf14b441c40a99aca03ca026c0ef19fe329201cc47903c9001601c80e7009a49c40269267009a4ccc668804d24da02a4002804d0782042493c81f1089a49da054c04d0152499a073c04d24d502a6026803924d638cc0548105009a46440269127015204dc033813501c2039c302917d020a013401783c7059a0f9c0c0903f07160054a1b413799a20134936410980ce15443b387f3100e24cc09540a999a204d4002804d01ce18140849275026e49c493680670c1249dc054933d24f21d9c39082f911721c0a09bc04d26a1021e5859596800b01340028d72809b021c026959c810f013407386032532021c02680e7059a410a043c04d252e01346688e3327de1f8409b8087225504de033806322ad)))) (q (q (ReplayFast.packedGroup 6 0x24516802d013200ec0f28d4d148e29441779527041900ee00d829b0046309c52e833b0032032c52680bf11e2123c0e58659001212ac2538a47082e292407e8a530aee02ba016c01b0536008c6138a5d003217ec00681d5001216e40da8a511c66132420d86c501fe076a011c24900360a6c03f85fb001a0754004898b005a297401d8657048a0d4c2eb85b709e6294401186690992106c51681db028a0ab407f403b80360a6c0168a5d001a00244c58019049201fc0ea89eb01aa03340ca847b09061944180825d1eee1d9452b852914a628b41b7837104ce169c055803180360a6c51689eb067a00640528249001a00240d987d10fa6202c3fc824f0546078c4d9804928721ff4471402d801a002400d829b003201fc0ea874b005a00c451682c9007603540ca848303ca29440ab8549008d00ee00d829b03aa00b40188a2d0cd20b22018c01b05361b14528402d801a002400d829b13160d042d98019014a500c46a87d5036100ae2a181750471008e00681d529120b2200fc1d5059217ec1fa834d0da2025c16140198046007c23b802d0046006400f801b053617ec00685f7022600c4015891f098a02740c183b100762944524804b148e47ec01682490732006c0ea83bd224249343fa921c807700640068113005a05fc020808702da092400d803c805700c400680190226006c14d803b0056012e006800900a2238a01dc1d5005a007c00c800d022601fc011809b03ca012c0298b0b010e002400d856b08320a6c0bf89eb00aa10f4aa08b7d047e00ec04089d080ab002400688e30d6a17ec2fb81d500aa1b4452c86510ec6295c161826705ba0b7c03989b3148e05940c183f9149e1abc02e4073892e18846b34055801a025c2a086e7149e0e8c02e405380fe17ec00685f70dbe1b5404b82ff0dce51741d1812100f5012e00d800d0032044c016824905360754164804102fe0224516404191be056c49d403199a2008a016c019003e0034018402380320034011802d0bb254640ab801f003200b424f84a300a6008c0ea861b00ea01040ea90408083007c011802d08d6127c25180190492006c14d808700820aac11e8a2c805b00b4022801b003e008c32b801904920a6c2fd800d009616f40ab808700aa1b640bf818d01fd012e0168045003e008c32b8019049201fc00681d5090a012c08983c70cd20b2417f805501b612da011c019003e00340168045004600c608b8156805b007c00d85fb001a1aca011c01b0536007c00c802d004600c412482ab00e617ec00686b300f901ce00681d50012238c51682c9009616f4028ca510276262a025c07f0bf612140a986d08063006c14d817f13d6093488d4023805a007c12e801900fe17ec006830101ca1e9c7e884c7004605fc03940238bf6007c12e800d00fe00b418087a71fa2131c022800d0032039400f85bb1f22092400d829b00fe0f1c02a82ff0fca0ddc16782dd025e51ec0118925140e28641c48982805b007c00c8249003617ec00685d90946127c016803101ca012c0b180410d660154022404180a6006c14d800d001205fc81688e3148e0104478404b8032007c251849f00a61284124801b03aa08d403a804b205a41bc81081c1211d00c6018801e807b029c058402d803e12847c8865a8033007c01685bd1f22546400c80a30063128432d4019805a3e442fd801f0b7a06ec06b86d9001a1f2c03f85f7001202d403184670106079420c85430a8e01440bb841d28ba4aec956801920a500b60168031003e092403f85fb03aa195c233865508ee07942a385490da219a40438089147e036c51e8a2f0c424b62016c031003e092400d807f0bf6003405a803d0162029c4bf80b906c600b40f28465047902e612482f50036077c05883ff0012026c041841904d627dc4e485a7177e39a44ff895302ce0364438801d0f2a4cdc0d7403d80360a6c03f81d513d600ec12684a3010611dc48f8a5303ca4a0c2a1803c816b007c124801b053601fc89e82f908ee119c04181e5123e294c2a19133007b294425a8a4e8063007c00d829b0bf6003412e803114a600f4898913d0aa21acc899403d807a006c14d803113d6007c01d824d0946011401680a28063007c01e80b50146127c24e801b0bee0ec40eb80b104920be40ef80a7227a00944f689ef0062184c71483971b3607ea05ac01f003602d413040a785f2093489e403d803e006c01e80a7005502d630980b18492006c0ea8e2a814f11f423580a2807b075400f86550036195c367825d053601fc00685f70012262c5298a5d14ae07142d38341014e02d420e8577092602c401e88f101ee1a9437d889514b621243a3843100e2066a05ac01b0536007c12e8a5314921274051802d08fa13b402240a780360a6c00f800d0012262c123845b0492029c524849d014600b4022807302ba217c15081292261029e00d829b003e195c52e8341038a075432a8a5704ba294c3678577092602c401e88f1014e44c42118570807b195c52e81d527621b3c25e803d148e28b4057c0e714a1029e00d829b003e195452b865714ba0d042fd800d04e6029c35980ae8163006c03f86290c561d1c52d40af8926006c14d801f04ba294c2d38045267a01cc09a81af0fa622444ec866d04020602051c07f03ca12142a383c6810716d4041409b803601fc00485d90ad6) (q (ReplayFast.packedGroup 6 0x57400880c90b7a172201dd26d00764b04949860b2562010c30192c3008a0b348244045802e08149dd80488087002493692932582182c9588e33226204fc01d838d059a50a482492c9002e081401391170542010a020c2f9012100ee93692a3027e013c02092a3009601149618025007602dc32180471c6645b43f091310b9247fc0178f1880970104004803b0c8607e405b81f303ea0a849498d6f23364b0410290491c3a456c74e825122da00ac037816f032e13f41498130808b012c0fc8053258a0104022803a80a70104028c0090c0219e41c785fe8097012c027d2c5008200ec321802502921f844038e452525012e02080090076190c05b838f247a07cc0fa92c9048e0a8494982f91c6a016c00840498c863cdc1039130808f08c49e5404589a200948b9858e8087190c0fb824700c63efa01dc03b0083560c958403f80121a041c981cf0bfd00ee95f92c100764a8c1e382cd079649b482480f3040a1f6c3cc8609258e06fc1d5919b196247fa01ec19128ae042c06383c880774a4c936802525824afcacd83c7079600f49628609258e00ec018403dab36057c33e8b5c807719bcac04039802e07fc155911680631a043d04023a4e2008c016c60b24d500ae0f2869707d5008e8a2860124e643a42108e33224e01940119271000a17cc30692650f421f049379267073a132c26991910056456c016883d27a60f2434b819702620a4c14582112a2100b680494a68057019481f87c32a09008e0048cd1014a00140378e1c803f00243de401b8012537a005c4a1001500662cc808f034500361da800502610026004860d00190026004824900360be496d400d8162002600c801b053601fc2fd800d0012008c00f802b0ec21d8c01680f503ca00c452b865101aa02ec08c403180360a6c01185fb003e01fc0158761003200b407a81e50dbe14a451689eb04920034004866304ce197423d825d14a6131c02282ab03c626cc01c88f101820a0c4c585a7007a00c201cc01b0536007c5168249003200b4331865d08f617ec011807f00561d8407a81e50dbe003412e84c7008a0aac529876f149e1ad40e5849b010a2942016c02300561d8c3b0801b0536007c5168019049201fc2fd800d0012195c329825314ae1dbc08c809703a60c2401680bb007202fc0f288f1039600ec76089b305a21de4152803f0c4a291c252841701fa1324022403f8492006c14d801f145a0064129802300561d8c3b085fb0232025c0e983090ca6295c3b7802d007202fc47881cb014a3b044d9807f001a02ec0f285f71fca03e444a8897008606b41048a4703561294038822f033609f201dc01b0536006401680bf11e201fc011802b0ec217ec00f87630232003405d81e50072195c5268a510b52194c52b848d014a213c101820d04ad00b600d829b0056195c5268a510b52008c3b085fb003e1d8c08c8a2d0032029403f800d0012262c19c814503661f4c427820d148e151440781e48057007c4b48022803f006c14d802b003e2962015c02300360a6c366802d14b9007e015802300360a6c2fd86db0da2007c32b865113d6099c52b401f804617ec36d86d10ec600ac00c801b05360754004803b003e0b0c06a82df0ca626cc1388a568077006c14d8a4d004617ec36d86d10ec22944297802b0d6a0064052807f001a002409a82bb007e291c01d803902ae203c2a381e48077097c0ea89eb04c608544d940398032006c14d8653017e295c13988f08057008c35a801b05360034004803914ba1b345288a59005603441fa88e3057600ec32b8653149a295c2468d670c4606244d9403b85b607241fa81350eda14bc01187630ec21ad400c80a500360a6c03f89eb01ea079401d8a4d012616a40e98309007e291c39d853f0ad601b45278a53008a12d4292824b1c8621a201fc5a9077208344338526807707241fa81350eda008c35a801900360a6c23d86510182097452b88f114a6126c0398085148e14fc527402b80360a6c011803914ba1b3452c8a510a5e006471987630ec201fc2fd800d001200ec20a8157007e03d406681e500920d8c2a1854702ee05d401580e3136500fe01186b50032006c14d80090cae194c52680cf14ae012424689b30f36188c681403b80360a6c01d4039804617ec3a586d1005b006400d829b005a27ac12d80230d6a02940068009012e105452881350b5600e40da898b06823db201cc74b0032006c03f85fb001a002401f84c9098a15b42a08039082e09d4093403f803238cc00d829b00fe07542b58a53039a0afa016c74b0046006400d829b00fe00340ea8009048e03d4330865b08f6120c12e81e514a600b404b82ff009e082c2a485410dce29444d9805711c6293c1d185ef096a08ca016c0230bf61b42011c01b0536008c0168a2d00f200ee16e8a06805b006c14d8023184e00b44f5865b03aa00ec0f189b3050a085401ec2e5140d00ee00d829b0046309c52e802d0cc2006423d825d14a616944f580c111e2099407a8eed014a01fc00680f1008a1ae41058a58805b008c00c824900360a6c2fd800d03aa0d440168135059206f451685b90556294471984c903b500b600d829b004600640658a4d017e23c424780a5001a002401680dd00f203ec471809713662964137803e805b006c14d80230032032c52680bf184e2974052807f001a) (ReplayFast.packedGroup 6 0x4f8c3058098801f1d5c01d80670cfe03ac00786010e621f5c9fd90a70996193c02c841d020202b4a7a400b8cfe09543ab8f3704b23a74330865b0ce60d9439c8717081e002c63c404faa7e008e016803b004601d40278051256e4af40fd851080a300ec0278035008e01b4011404f806a00b40238075004612cc2b7803b009e023414d929103f62954055801b2571013e01d8025016e12cc021804f209e014497292070482019c17c8825104200bc85e8087227101de0a081431d75013e1c78025016e4a7c8fc855100ce2094017804f033e2104a3440758046011c01a803b00f601b494892b7084208c4033802501463b0c41f82a1081201dc731406d804a010c041808900da019c9c3807480f700d40168023008e00ec03d929100ce009403e91fd012e4e1c89740979e6e3a7415081f9222d01f601a8e39008d01ee33f8025096600ec021923d16ba019c03d904f240e38cc89c802f104a153409c87b30e72453203dc02523f24a6c94b84d102d2208c2a6807b2085008e0168047096600d401d926b0086008c2b79279267a499c03e92730842029a03ed26724f20e3c14d8067033a38cc89380e11982006c93a84d10c8a3d2c3f880b3044d008e0168047007601f49398421071e019c1ce84d124ea008c09b407d871e011c33f9271006a00b403e801b008647d401d8067104640fc8ad8757046d011e3cf91a72312011c0c9408f804e005c03c4047805a011c01a803b01224a7404792e6812349843048199252d020e8e0920480eb470489b406d970a3edc74e40578a3200a4a504047805a00d401d8047012e18240364047a47a011c8ba904f1e75011e971904f253900b6041802d008e4a92021c38f0582010a023c035259600ec023860b2565011e033926f004a4704966804725a6023c94a4049a2b6453c2038e30808f0e3c937867f00922d740028555252a480474d8785005e3a92016c02d24d24a9c01d8047006a020c033928f03ae01d40b98bbb232e07e4158403f805201e2016c083008e00d401f803b005a015c79280250c164b6ca6a920280af00fc02b80050115015e012803b072600c40fd91fd2522019c14688070ffe1e149eb802f27da08bc02b402da4e2026c016407980ce186479a8ed8808f020c02392a70726029403ac0310c164a82023c03b006a024401f839300f2029403a80250d02027430592d5240600dc023409d804a4adc033809c80f30e4c03c953c815b00dc019911a814b001409b4091a4e201d40164083810653ec96840838106024401a803b25ce4ab493b808f253902460c7803501063864304803b252e023c96d4083806a00ec0489277255a4b64041929c8147019c9be40838d060e4c04080a3000a00941c9804b1d364824012806729d21e14211802f217e020c89d40a38c164aea04ec50d26f9025e8e092d48123063c04880938c1e42a2048c03b0d06012c70c802500ce38cc3049203226a48d494b408f804a0be404782a105121ffc40193d72766077467f812a811f07d40fb81f9048e1f9c9f4812a80e701cc94f4089a3824a62039d4c3241501b695691c125bd00e60149436806b00d4932806d00724a349428695059a4104942927b05f202a201cc03b006a01b49469265177a49f401c807301124a24305927f00ce1112044c6950cf249f41c78551004a019c0489287084208c4409861f0c2e07aa039c69501364a0a036c03500721a540368035177a4994039867f00ba4a1c1c684b324f6022400b814c8113353c1788139026d01ce036803524ca00e45de803b24fa1a54012867f071e01cc943801b0102022404b91f681130e3c00d928909a219fc040806702d2208c2a6904100f7456c1cf407380ce10841188cd50fe6221c0748633048e198c193406d806a00e45de928300da019434a406d806a00e45de927d072619fc036928701020014047406d80e61a5201cd285006b2ef401d8035011212cc306807b24e200e42b782cd042e024a01cc38d00da04dc04b803881270a6c938904d25b64a5c0ff855105f23402044c035177a183403d927125961a040258039859a480c8268039252d019601e868102160f1ca9783c9046e0dcc10d81870445018695e92b72522336c8cc40358126029401a82190076183496d92d703da4a5a01ac219177a0294049803b1cb6197c03d8025016e19e41c7860d01224b54210822109a6467c04e9203006a018485c8089226a0194051409d9c660274a97916d02ea044c1fe40ab89a24f6a053c19d279a191441e40a5977a01ec8b3809b82be022a049c21900f6024c5de809b1cb5028e01a8108813b38cc08d8f928137009430692d5046204440be913481272ef4049807a81334b5c95a93932405025e1e380c518f20aeca3240938cfe0e3c00d8757078e08dc2a28c7880130024056408b8012022a048c0091c81023e00483dc81130024351408780124c92042c00905ed020e00493b8802300240084081801217fa03fc54d0f6501f626584d1001e49d203dc60d0c264ad203cc009000a19fc1ee407582be087a039c11d0f3a2cb2038c16b071a07bc1e4406d80122b1202ec00911d9016e0e880671c79013e004804e80af002489793b9216501560f892d480a700b4938404fa2564ee4857404b991e041c3ce404980120492023c06701dd01160f89272808700240fb813d0792))) (q (ReplayFast.packedGroup 6 0x15340fd806329ee003c00f82290e3e001435e4017a57a05e495b40038006007a007c8bb0519002e003800d257a002c8594007801a001c9484009801a49aa003c001001a44bc006800f000e0e44002953d1fcd001e1c8800f000a001c33d8080800f003c006800707220014a9e80030012018c0028085002e00949b34009816e002200bc391000a54f40429367271a4e3c9c58f79246a227c2848114800f0034003400f801a49ac006801f000f018c00790b28007001400387cd087a000c20c40158c1e182c9b140118002004412c8f3708f60e0c776810e8027182c02690dc801700740054011828e0002007c22f003a3b9c31b400b80be002a006ccd10001002e1178ec30542548a004c1a126d1000e182939e8003000c01a803b0012002c009801500ce0034008800f096615bc00c863505f2154400085172a6a3bfc42b845b2766218c0b0400180ce006431a82f905364ad400d8247002e0004014802f03e607dc823912f03f20af403495ab0449005e2a882f900ce005c82381f300f207dc107801d054205bc8598e6304624adc6e6805d0896090a00bc06702a9003e31a800f0d02005c305805d25aa336c01640178d0201740df80608023037c006c03b00ce0054009800b0012000c01a810b002e008c259856f004e00448b68e331bf607941669055203a15440178825003a00848059023032e112425f84fb0b3a0034302860306461d0a013d20b1c66446c01382cd2059009e17c808e8047008c16680270023019c0088ead25b61f8407940278056412a011c02b2401005e0858067253e47e4013855122da38cc6fd81e5225600bc412801d0042005c85791950046410a013c10b252a1a0401e803102be04141668237004e07a42794023889213ec79c4019aa9647f200ac0150006002400980350076006433f805d00ce008c3ab8e11048e03a40d287f103f24f4c71f40238cfe0174011402d837e467a011d0a5256d006601d8065004500560018009006a005406f803b0966008a00ad2950006002403280de8027002c0048003006a00ec8fa9267003249e414d802d24de15bc99e803724d6004c166903e8027019c01b926b02160be41ca8029104a004c00a90ad232245b46fd81e5097e11246b994831ac2389201bc5171d7617c41508f37224d00b601a805300571a040af8b5c8033014c01d80350006002400c80238cfe01741c68757026e04e46fd8f731c220bc48a6831d08b6091c03f93f680330194029400b801200d401d8b4b048e010c71c800b0036047c17c801880374af40fd8019900a04aa007d3b52565002e02180de8013000c01d80090036002c007927680230be400b803e801f003c94e920925ce0be4033828d100e3ab404f400b801200ec00880230012006c008803b00060064166800a803312cc9339279033a4cf479791f48023024c004803b0036019c0018f3b29f60044166860924064b6c8cf80412099004601a800300760b34008814b107a210412393d30f1604ac0394011871a04140b582cd09e2004420e915d003254cc22d812c804f46548fc9043215e3ab41178cd28037006c007801b0125008e307929103324af200dc0090006006c93b929d25ce0be4166905301524b6200dc01b0012024401d401b801200ec00180350046009c01592d3252a1a140bc801a80570b34061810700e20f24085952f021a16f40f284e904260ed2013c03b006a000c0048023053649bc93c9275078e01c40ce949d0242373c9384023807a0b3493792d30d3e4a54825801700f2009c752401b80ba4b32005c0670c124b6c82692030aa2005c02b40098012024c0074009801200ec033800325b2027c93b814f1c6644ea004c03b0046000c01d82cd001238640338609252e480c82682af002e00e2004c0030c060b3401a923d001600ec70c800900ce45d43049297233e413471984d5004244d401394370d8e52fa004c003020600241e383e51c6601bc8b684be801f216495d400b8f3e002c001803b25764acc341805d03e24ada005c03b006a000c005800f0036008c01d92df24124b640339087013d008e30480548037003c00d92d103e24b3200dc6830095003e005805d059a1a0c8259295002e019c71981332265002e93b926f0d06017402240038016000caad92a0800700b4005928f0076019c9348047096600d4007856f2a1e4abc14d81d700064aa402d87670fe5000e02191fb071e019c9348f51004644b407081a7198220940d4801d002e46cc8b6801b21624114955915b00561914203819700064f6c41e8e251892133404a91628047010c8fd806724d209548a781bd198201dc412801d002e46cc8589045009203b40bd8384801f0e3c016800b251e00ec0339269008e12cc00792a9046204dc09c82f11cc60a84642400f808e19fc0058035008647ec01d806724d22d749538155208a456c3ab8184801700ec005802d009e009401180b7008e00d400780671c6e00dc30592db226a480c28b85f0806f55b41608b4b02b209dc050821d02e25512007cf372a76019c15080251e4a003c01b954a801f1e14305880728a64b6a005c04f0046011c01680350076002c0078757004a019c70882471c7202b43c287f30c1644d405e92d4801f002c3ab935c801719fc01283b7016e12cc01d800b00ce1d5c007805105821b62028c0ad0f06) (q (ReplayFast.packedGroup 2 0x4003800500060094aad4003800600148828007801600040048007000a0054007806b011500260008007000a002440b80b7003e003a004c005000e559c002800922c2002400280010006003e0198012801739840024009800a3984003d33b000b00240069291001a44bc0008007001a002c95e80170f52) (ReplayFast.packedGroup 0 0x680030002184c4594003ab26000600880052a7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39119 : (runProg 6 (evenMask 217) (s39119,get4 s39119 0) p39119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h26 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s39119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,Z6680,(R u1 Z3 1)⟩,⟨Z993,Z4418,(R (R Z7300 u13 13) u77 77),Z993⟩,⟨Z1873,Z5069,Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R Z5645 u26 26),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z266,Z3764,(R Z6842 u116 116),Z266⟩,⟨(R u96 Z1242 96),Z4602,(R (R Z7415 u13 13) u77 77),(R u96 Z1242 96)⟩,⟨(R u119 Z2022 119),Z5217,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2933 113),(R Z5842 u107 107),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z405,(R Z4026 u107 107),(R Z7016 u116 116),Z405⟩,⟨(R (R Z1515 u77 77) u89 89),Z4770,(R Z7526 u82 82),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2183,Z5368,Z2183,Z2183⟩,⟨Z3121,Z6168,Z3121,Z3121⟩⟩,⟨⟨Z613,Z4200,(R Z7177 u89 89),Z613⟩,⟨(R u96 Z1653 96),(R Z4931 u107 107),Z7762,(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),Z5505,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R Z6350 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z6742 u116 116),(R u1 Z43 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z4454 u26 26),Z7325,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1930,Z5093,Z1930,Z1930⟩,⟨Z2645,(R Z5711 u107 107),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u66 66),Z3854,Z6912,(R Z298 u66 66)⟩,⟨Z1360,Z4666,(R (R Z7444 u13 13) u77 77),Z1360⟩,⟨(R u112 Z2064 112),(R Z5240 u26 26),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z5871,Z2988,Z2988⟩⟩,⟨⟨Z495,Z4066,Z7059,Z495⟩,⟨(R u96 Z1557 96),(R Z4800 u26 26),(R Z7565 u82 82),(R u96 Z1557 96)⟩,⟨Z2210,(R Z5404 u107 107),Z2210,Z2210⟩,⟨Z3163,(R (R Z6234 u13 13) u77 77),Z3163,Z3163⟩⟩,⟨⟨(R Z720 u77 77),Z4238,(R (R Z7197 u13 13) u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z4981 u26 26),(R Z7805 u116 116),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z5539,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,(R Z6428 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3670,(R (R Z6780 u13 13) u77 77),Z159⟩,⟨(R Z1145 u85 85),Z4506,Z7360,(R Z1145 u85 85)⟩,⟨Z1959,Z5127,Z1959,Z1959⟩,⟨Z2776,Z5748,Z2776,Z2776⟩⟩,⟨⟨Z335,Z3875,(R (R Z6945 u13 13) u77 77),Z335⟩,⟨Z1406,Z4710,(R (R (R Z7462 u13 13) u77 77) u116 116),Z1406⟩,⟨(R Z2130 u107 107),Z5263,(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨(R u51 Z3016 51),(R Z6008 u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z529,Z4106,(R (R Z7084 u82 82) u89 89),Z529⟩,⟨(R u32 Z1582 32),Z4850,(R Z7620 u116 116),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z5439 u26 26),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3205,(R (R (R Z6296 u13 13) u77 77) u82 82),Z3205,Z3205⟩⟩,⟨⟨Z775,Z4298,Z7225,Z775⟩,⟨(R u51 Z1785 51),Z5013,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2456 48),(R Z5597 u26 26),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3451,Z6557,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3710,(R Z6804 u82 82),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z4556,(R Z7387 u116 116),(R u32 Z1203 32)⟩,⟨(R Z2001 u55 55),Z5173,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5785,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z365,Z3982,(R Z6989 u89 89),Z365⟩,⟨(R u96 Z1445 96),Z4743,(R (R Z7482 u13 13) u77 77),(R u96 Z1445 96)⟩,⟨Z2162,Z5310,Z2162,Z2162⟩,⟨Z3075,(R Z6078 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z567,Z4152,Z7138,Z567⟩,⟨(R u32 Z1636 32),Z4906,(R (R Z7720 u89 89) u116 116),(R u32 Z1636 32)⟩,⟨Z2333,(R Z5475 u107 107),Z2333,Z2333⟩,⟨(R u119 Z3254 119),(R (R Z6319 u13 13) u77 77),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z936,Z4358,Z7263,Z936⟩,⟨Z1843,Z5049,Z1843,Z1843⟩,⟨(R u112 Z2478 112),(R (R Z5619 u26 26) u107 107),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3495,(R Z6608 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,Z6712,(R u65 Z29 65)⟩,⟨Z1011,(R Z4428 u26 26),(R (R Z7305 u13 13) u77 77),Z1011⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5075 u26 26),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z5653,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z276,Z3823,(R Z6863 u116 116),Z276⟩,⟨(R (R (R Z1275 u9 9) u17 17) u26 26),Z4614,(R (R Z7420 u13 13) u77 77),(R (R (R Z1275 u9 9) u17 17) u26 26)⟩,⟨(R u48 Z2032 48),Z5226,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z5852,Z2958,Z2958⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4034,Z7028,(R (R Z455 u77 77) u89 89)⟩,⟨Z1519,Z4775,(R (R Z7533 u82 82) u116 116),Z1519⟩,⟨Z2187,(R Z5376 u107 107),Z2187,Z2187⟩,⟨Z3134,(R Z6180 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z671,Z4210,(R Z7182 u116 116),Z671⟩,⟨(R u96 Z1657 96),Z4943,Z7774,(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),(R Z5510 u26 26),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,(R Z6370 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,Z6757,(R u1 Z90 1)⟩,⟨Z1095,(R Z4466 u26 26),(R Z7344 u89 89),Z1095⟩,⟨Z1937,Z5101,Z1937,Z1937⟩,⟨Z2734,Z5724,Z2734,Z2734⟩⟩,⟨⟨Z305,Z3861,(R Z6926 u116 116),Z305⟩,⟨Z1373,(R Z4676 u107 107),(R (R Z7448 u13 13) u77 77),Z1373⟩,⟨(R u112 Z2071 112),(R Z5246 u26 26),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,Z5934,Z2993,Z2993⟩⟩,⟨⟨Z504,Z4074,(R (R Z7069 u13 13) u77 77),Z504⟩,⟨(R u96 Z1561 96),(R Z4807 u107 107),(R Z7583 u89 89),(R u96 Z1561 96)⟩,⟨Z2242,Z5413,Z2242,Z2242⟩,⟨Z3180,(R Z6252 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z742,Z4250,(R Z7202 u82 82),Z742⟩,⟨Z1752,(R Z4986 u26 26),Z7824,Z1752⟩,⟨(R u48 Z2406 48),Z5544,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R Z6504 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z184,Z3677,(R (R Z6785 u13 13) u77 77),Z184⟩,⟨(R u21 Z1151 21),Z4518,Z7367,(R u21 Z1151 21)⟩,⟨Z1968,Z5143,Z1968,Z1968⟩,⟨(R Z2782 u117 117),Z5752,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z342,Z3879,(R Z6950 u82 82),Z342⟩,⟨(R Z1410 u89 89),Z4722,(R (R Z7467 u13 13) u77 77),(R Z1410 u89 89)⟩,⟨(R Z2135 u107 107),Z5269,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3026,(R (R Z6041 u13 13) u77 77),Z3026,Z3026⟩⟩,⟨⟨(R Z533 u9 9),Z4118,(R Z7090 u82 82),(R Z533 u9 9)⟩,⟨(R u96 Z1602 96),Z4857,(R Z7689 u89 89),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z5447,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3210,(R (R (R Z6306 u13 13) u77 77) u89 89),Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4314,(R Z7243 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),Z5019,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u48 Z2462 48),(R Z5601 u26 26),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3456,Z6569,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3724,Z6809,(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z4564,(R (R (R Z7401 u13 13) u77 77) u82 82),(R u32 Z1212 32)⟩,⟨Z2007,(R Z5179 u107 107),Z2007,Z2007⟩,⟨(R Z2862 u55 55),Z5801,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z378,Z3994,(R Z6995 u116 116),Z378⟩,⟨(R u96 Z1452 96),Z4751,(R (R Z7490 u82 82) u89 89),(R u96 Z1452 96)⟩,⟨Z2167,(R Z5321 u107 107),Z2167,Z2167⟩,⟨Z3082,Z6092,Z3082,Z3082⟩⟩,⟨⟨Z587,Z4162,Z7143,Z587⟩,⟨(R u32 Z1640 32),Z4911,(R Z7735 u116 116),(R u32 Z1640 32)⟩,⟨(R Z2343 u77 77),Z5483,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6324 u13 13) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u51 Z954 51),Z4374,Z7273,(R u51 Z954 51)⟩,⟨Z1848,Z5056,Z1848,Z1848⟩,⟨(R u112 Z2482 112),(R Z5625 u26 26),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3515,(R Z6629 u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3613,Z6723,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1023,(R Z4436 u26 26),(R Z7310 u82 82),Z1023⟩,⟨Z1912,Z5081,Z1912,Z1912⟩,⟨(R u51 (R u49 Z2590 49) 51),Z5671,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z283,Z3829,(R (R Z6886 u13 13) u77 77),Z283⟩,⟨Z1349,Z4634,(R (R (R Z7435 u13 13) u77 77) u89 89),Z1349⟩,⟨(R u48 Z2041 48),Z5231,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2973,(R Z5859 u107 107),Z2973,Z2973⟩⟩,⟨⟨(R (R Z480 u9 9) u26 26),Z4048,(R (R Z7038 u13 13) u77 77),(R (R Z480 u9 9) u26 26)⟩,⟨(R u32 Z1533 32),Z4779,(R (R Z7546 u82 82) u116 116),(R u32 Z1533 32)⟩,⟨Z2200,Z5383,Z2200,Z2200⟩,⟨Z3141,Z6199,Z3141,Z3141⟩⟩,⟨⟨(R Z695 u13 13),Z4218,(R (R (R Z7188 u13 13) u77 77) u82 82),(R Z695 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4957,(R Z7782 u116 116),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),(R (R Z5515 u26 26) u107 107),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R Z6396 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,Z6766,(R u1 Z100 1)⟩,⟨(R u21 Z1102 21),Z4478,(R Z7348 u89 89),(R u21 Z1102 21)⟩,⟨Z1950,(R Z5116 u26 26),Z1950,Z1950⟩,⟨Z2754,(R Z5738 u107 107),Z2754,Z2754⟩⟩,⟨⟨Z310,Z3866,(R (R Z6936 u13 13) u77 77),Z310⟩,⟨Z1378,(R Z4688 u107 107),(R (R Z7453 u13 13) u77 77),Z1378⟩,⟨Z2079,Z5254,Z2079,Z2079⟩,⟨Z2997,Z5962,Z2997,Z2997⟩⟩,⟨⟨(R Z510 u66 66),Z4086,(R (R Z7074 u13 13) u77 77),(R Z510 u66 66)⟩,⟨(R u32 Z1574 32),Z4816,Z7598,(R u32 Z1574 32)⟩,⟨(R u48 Z2249 48),(R Z5431 u26 26),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,Z6265,Z3189,Z3189⟩⟩,⟨⟨(R Z748 u13 13),Z4266,(R (R Z7209 u82 82) u116 116),(R Z748 u13 13)⟩,⟨(R Z1761 u66 66),Z4994,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2410 48),Z5586,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3424,(R Z6532 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3688,(R (R Z6790 u13 13) u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R u119 Z1181 119),(R Z4530 u107 107),Z7375,(R u119 Z1181 119)⟩,⟨Z1972,Z5153,Z1972,Z1972⟩,⟨(R u119 Z2821 119),(R Z5768 u107 107),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z349 u67 67),Z3883,(R Z6958 u82 82),(R Z349 u67 67)⟩,⟨(R u32 Z1418 32),Z4733,(R (R Z7472 u13 13) u77 77),(R u32 Z1418 32)⟩,⟨Z2144,Z5288,Z2144,Z2144⟩,⟨(R (R Z3046 u107 107) u115 115),(R Z6048 u82 82),(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨Z544,Z4130,Z7099,Z544⟩,⟨(R u96 Z1606 96),(R Z4862 u107 107),(R (R Z7699 u89 89) u116 116),(R u96 Z1606 96)⟩,⟨Z2312,Z5455,Z2312,Z2312⟩,⟨Z3234,(R (R Z6311 u13 13) u77 77),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4326,(R Z7251 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z5032,Z1821,Z1821⟩,⟨(R u48 Z2469 48),(R Z5606 u26 26),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3463,Z6576,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z247,Z3741,Z6813,Z247⟩,⟨(R u32 Z1219 32),Z4576,(R (R (R (R Z7405 u13 13) u77 77) u82 82) u116 116),(R u32 Z1219 32)⟩,⟨Z2014,Z5191,Z2014,Z2014⟩,⟨(R u119 Z2869 119),Z5815,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z385,Z4006,(R Z7003 u116 116),Z385⟩,⟨Z1466,Z4757,(R (R Z7513 u82 82) u89 89),Z1466⟩,⟨Z2171,(R Z5343 u26 26),Z2171,Z2171⟩,⟨(R Z3100 u116 116),(R (R Z6112 u13 13) u77 77),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z593,Z4174,Z7147,Z593⟩,⟨(R u96 Z1645 96),(R Z4915 u107 107),(R Z7742 u116 116),(R u96 Z1645 96)⟩,⟨(R Z2347 u77 77),(R Z5495 u107 107),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6330 u13 13) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z984 u115 115),Z4388,Z7284,(R Z984 u115 115)⟩,⟨Z1859,(R Z5060 u26 26),Z1859,Z1859⟩,⟨(R u112 Z2487 112),(R (R Z5632 u26 26) u107 107),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3522,Z6634,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3617,Z6729,(R u1 Z39 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4446 u26 26) u107 107),(R Z7317 u82 82),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1922 u117 117),(R Z5089 u26 26),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u51 Z2635 51),(R Z5697 u107 107),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z293,Z3842,Z6904,Z293⟩,⟨(R Z1356 u89 89),(R Z4650 u107 107),(R (R (R Z7439 u13 13) u77 77) u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2048 48),(R Z5236 u26 26),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2983,Z5866,Z2983,Z2983⟩⟩,⟨⟨Z488,Z4056,(R Z7047 u116 116),Z488⟩,⟨(R u96 Z1547 96),Z4789,(R (R Z7555 u82 82) u116 116),(R u96 Z1547 96)⟩,⟨Z2205,Z5395,Z2205,Z2205⟩,⟨(R Z3155 u117 117),(R Z6209 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z716,Z4228,(R (R Z7193 u13 13) u77 77),Z716⟩,⟨Z1725,Z4968,Z7790,Z1725⟩,⟨(R u112 Z2389 112),Z5525,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3352,Z6418,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z6772,(R u1 Z104 1)⟩,⟨Z1141,(R Z4490 u107 107),Z7353,Z1141⟩,⟨Z1955,(R (R Z5121 u26 26) u107 107),Z1955,Z1955⟩,⟨Z2772,Z5744,Z2772,Z2772⟩⟩,⟨⟨Z328,Z3871,(R (R (R Z6940 u13 13) u77 77) u116 116),Z328⟩,⟨Z1395,Z4702,(R (R Z7458 u13 13) u77 77),Z1395⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5259,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z5994,Z3006,Z3006⟩⟩,⟨⟨Z518,Z4094,(R (R Z7079 u13 13) u77 77),Z518⟩,⟨(R u32 Z1578 32),(R Z4831 u26 26),Z7607,(R u32 Z1578 32)⟩,⟨(R u48 Z2259 48),(R Z5435 u26 26),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3193,Z6284,Z3193,Z3193⟩⟩,⟨⟨(R Z771 u77 77),Z4282,Z7219,(R Z771 u77 77)⟩,⟨Z1770,Z5000,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z5590 u26 26),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,Z6541,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3703,(R Z6796 u82 82),(R Z192 u67 67)⟩,⟨(R u119 Z1193 119),Z4542,Z7381,(R u119 Z1193 119)⟩,⟨Z1976,Z5163,Z1976,Z1976⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z5777 u107 107),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z354,Z3974,Z6969,Z354⟩,⟨(R u32 Z1431 32),(R Z4738 u26 26),(R (R (R Z7477 u13 13) u77 77) u116 116),(R u32 Z1431 32)⟩,⟨Z2157,Z5305,Z2157,Z2157⟩,⟨(R (R Z3051 u107 107) u115 115),Z6068,(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4142,(R (R Z7122 u89 89) u116 116),(R (R Z562 u67 67) u107 107)⟩,⟨(R u32 Z1630 32),Z4899,(R Z7707 u89 89),(R u32 Z1630 32)⟩,⟨Z2326,Z5463,Z2326,Z2326⟩,⟨Z3249,(R (R Z6315 u13 13) u77 77),Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z905 u17 17) u26 26) u50 50),Z4342,Z7257,(R (R (R Z905 u17 17) u26 26) u50 50)⟩,⟨Z1830,Z5037,Z1830,Z1830⟩,⟨(R u112 Z2474 112),(R Z5612 u26 26),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3488,Z6596,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z261,Z3760,(R (R Z6833 u89 89) u116 116),Z261⟩,⟨(R u96 Z1235 96),Z4586,(R (R (R Z7410 u13 13) u77 77) u82 82),(R u96 Z1235 96)⟩,⟨Z2018,Z5211,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z5834,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,Z4014,(R Z7010 u116 116),Z392⟩,⟨(R u21 Z1484 21),(R Z4762 u107 107),(R Z7522 u82 82),(R u21 Z1484 21)⟩,⟨Z2179,(R Z5351 u26 26),Z2179,Z2179⟩,⟨Z3105,Z6136,Z3105,Z3105⟩⟩,⟨⟨Z601,Z4190,(R Z7161 u116 116),Z601⟩,⟨(R u96 Z1649 96),(R Z4924 u26 26),(R Z7748 u116 116),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z5501,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,(R (R Z6342 u13 13) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z989,Z4404,(R (R (R Z7296 u13 13) u77 77) u89 89),Z989⟩,⟨(R Z1868 u116 116),Z5065,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2518 113),(R (R Z5638 u26 26) u107 107),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R Z6656 u116 116),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,Z6684,(R u1 Z4 1)⟩,⟨Z999,(R Z4422 u26 26),(R (R (R Z7301 u13 13) u77 77) u116 116),Z999⟩,⟨Z1880,Z5070,Z1880,Z1880⟩,⟨(R u113 Z2554 113),(R Z5646 u26 26),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3810,Z6849,Z267⟩,⟨(R u96 Z1244 96),Z4604,(R (R Z7416 u13 13) u77 77),(R u96 Z1244 96)⟩,⟨(R u119 Z2023 119),(R Z5222 u26 26),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2936 113),Z5845,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4028 u107 107),Z7017,(R u65 Z434 65)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z4771 u26 26),(R Z7528 u82 82),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2184,Z5371,Z2184,Z2184⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6174 u13 13) u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z614,(R Z4202 u26 26),Z7178,Z614⟩,⟨(R u96 Z1654 96),Z4933,(R Z7770 u116 116),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),Z5506,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,(R Z6361 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R (R Z6749 u13 13) u77 77),(R u1 Z44 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4458 u26 26),(R Z7326 u116 116),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1931,Z5095,Z1931,Z1931⟩,⟨Z2646,Z5712,Z2646,Z2646⟩⟩,⟨⟨(R Z299 u66 66),Z3858,Z6915,(R Z299 u66 66)⟩,⟨Z1362,Z4668,(R (R Z7445 u13 13) u77 77),Z1362⟩,⟨(R u112 Z2065 112),(R (R Z5241 u26 26) u107 107),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z5872,Z2989,Z2989⟩⟩,⟨⟨Z497,Z4068,(R Z7062 u116 116),Z497⟩,⟨(R u96 Z1558 96),Z4802,(R Z7579 u89 89),(R u96 Z1558 96)⟩,⟨Z2211,(R Z5406 u107 107),Z2211,Z2211⟩,⟨Z3164,(R Z6240 u82 82),Z3164,Z3164⟩⟩,⟨⟨(R Z721 u77 77),Z4240,(R (R Z7199 u13 13) u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z4982 u26 26),Z7809,(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z5540,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,Z6432,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R (R (R Z6782 u13 13) u77 77) u89 89),Z160⟩,⟨(R (R Z1146 u82 82) u85 85),Z4510,Z7363,(R (R Z1146 u82 82) u85 85)⟩,⟨Z1960,Z5129,Z1960,Z1960⟩,⟨Z2779,Z5749,Z2779,Z2779⟩⟩,⟨⟨Z336,Z3876,(R Z6946 u82 82),Z336⟩,⟨(R Z1407 u89 89),Z4714,(R (R Z7463 u13 13) u77 77),(R Z1407 u89 89)⟩,⟨(R Z2131 u107 107),Z5264,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u51 Z3017 51),Z6020,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z530,Z4110,(R Z7086 u82 82),Z530⟩,⟨(R u96 Z1599 96),Z4852,(R Z7621 u116 116),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z5440 u26 26),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3206,(R (R Z6297 u13 13) u77 77),Z3206,Z3206⟩⟩,⟨⟨Z777,Z4302,(R Z7238 u89 89),Z777⟩,⟨(R Z1787 u33 33),Z5014,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2458 48),(R Z5598 u26 26),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,Z6561,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3716,(R Z6805 u82 82),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1206 32),Z4558,Z7395,(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),Z5174,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2840,Z5788,Z2840,Z2840⟩⟩,⟨⟨Z366,Z3984,(R Z6990 u89 89),Z366⟩,⟨(R u96 Z1446 96),Z4744,(R (R Z7486 u13 13) u77 77),(R u96 Z1446 96)⟩,⟨Z2164,Z5312,Z2164,Z2164⟩,⟨Z3077,(R Z6080 u116 116),Z3077,Z3077⟩⟩,⟨⟨Z568,Z4154,(R Z7139 u116 116),Z568⟩,⟨(R u32 Z1637 32),Z4907,(R (R Z7721 u89 89) u116 116),(R u32 Z1637 32)⟩,⟨Z2335,Z5476,Z2335,Z2335⟩,⟨(R u119 Z3255 119),(R (R Z6320 u13 13) u77 77),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z941,Z4362,(R Z7266 u116 116),Z941⟩,⟨Z1844,Z5050,Z1844,Z1844⟩,⟨(R u112 Z2479 112),(R Z5620 u26 26),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3496,Z6609,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z6716 u13 13) u77 77),(R u65 Z30 65)⟩,⟨Z1014,(R Z4430 u26 26),(R (R Z7306 u13 13) u77 77),Z1014⟩,⟨(R (R Z1897 u33 33) u53 53),Z5078,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z5656,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z277,Z3826,Z6867,Z277⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57),Z4616,(R (R Z7421 u13 13) u77 77),(R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57)⟩,⟨(R u48 Z2035 48),Z5227,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2968 u26 26) u50 50) u57 57),(R Z5855 u107 107),(R (R (R Z2968 u26 26) u50 50) u57 57),(R (R (R Z2968 u26 26) u50 50) u57 57)⟩⟩,⟨⟨Z459,Z4038,Z7029,Z459⟩,⟨(R u32 Z1521 32),Z4776,(R Z7534 u82 82),(R u32 Z1521 32)⟩,⟨Z2188,Z5378,Z2188,Z2188⟩,⟨Z3135,Z6181,Z3135,Z3135⟩⟩,⟨⟨(R Z692 u13 13),Z4212,Z7183,(R Z692 u13 13)⟩,⟨(R u96 Z1658 96),(R Z4946 u107 107),(R Z7776 u116 116),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),(R Z5511 u26 26),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,(R (R Z6378 u82 82) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z6758 u116 116),(R u1 Z91 1)⟩,⟨(R u21 Z1096 21),(R Z4468 u26 26),(R Z7345 u89 89),(R u21 Z1096 21)⟩,⟨Z1943,(R Z5102 u26 26),Z1943,Z1943⟩,⟨Z2748,Z5727,Z2748,Z2748⟩⟩,⟨⟨Z307,Z3862,Z6930,Z307⟩,⟨Z1374,(R Z4678 u107 107),(R (R Z7450 u13 13) u77 77),Z1374⟩,⟨(R u112 Z2073 112),Z5247,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,Z5954,Z2994,Z2994⟩⟩,⟨⟨(R Z506 u66 66),Z4078,(R (R (R Z7071 u13 13) u77 77) u89 89),(R Z506 u66 66)⟩,⟨Z1570,Z4808,Z7590,Z1570⟩,⟨(R u48 Z2243 48),Z5414,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,Z6253,Z3181,Z3181⟩⟩,⟨⟨Z743,Z4254,(R Z7205 u82 82),Z743⟩,⟨Z1755,(R Z4989 u26 26),Z7847,Z1755⟩,⟨(R u48 Z2407 48),Z5547,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3412,(R Z6506 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z185,Z3680,(R (R Z6786 u13 13) u77 77),Z185⟩,⟨(R u21 Z1159 21),Z4520,Z7368,(R u21 Z1159 21)⟩,⟨Z1969,Z5149,Z1969,Z1969⟩,⟨(R Z2783 u117 117),Z5760,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z346,Z3880,(R Z6951 u82 82),Z346⟩,⟨Z1411,Z4726,(R (R (R Z7468 u13 13) u77 77) u116 116),Z1411⟩,⟨Z2136,Z5270,Z2136,Z2136⟩,⟨Z3029,(R (R Z6042 u13 13) u77 77),Z3029,Z3029⟩⟩,⟨⟨(R Z536 u9 9),Z4122,(R Z7092 u82 82),(R Z536 u9 9)⟩,⟨(R u96 Z1603 96),Z4858,(R (R Z7691 u89 89) u116 116),(R u96 Z1603 96)⟩,⟨(R Z2292 u107 107),Z5449,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3211,(R (R (R Z6308 u13 13) u77 77) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4318 u26 26),(R Z7247 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5028,Z1818,Z1818⟩,⟨(R u48 Z2464 48),(R (R Z5602 u26 26) u107 107),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3458,Z6570,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,Z6810,(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),(R Z4566 u107 107),(R (R (R Z7402 u13 13) u77 77) u82 82),(R u32 Z1215 32)⟩,⟨(R u119 Z2009 119),Z5186,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2864 u55 55),Z5809,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z379,(R Z3998 u26 26),Z6996,Z379⟩,⟨(R u96 Z1456 96),Z4752,(R Z7491 u82 82),(R u96 Z1456 96)⟩,⟨Z2168,Z5333,Z2168,Z2168⟩,⟨Z3088,Z6102,Z3088,Z3088⟩⟩,⟨⟨Z588,Z4164,Z7144,Z588⟩,⟨(R u32 Z1642 32),Z4912,Z7738,(R u32 Z1642 32)⟩,⟨(R Z2344 u77 77),Z5489,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6326 u13 13) u77 77) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z955 51),Z4378,(R Z7278 u116 116),(R u51 Z955 51)⟩,⟨Z1851,Z5057,Z1851,Z1851⟩,⟨(R u112 Z2483 112),(R (R Z5626 u26 26) u107 107),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3517,(R Z6630 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,Z6724,(R u1 Z36 1)⟩,⟨(R Z1036 u82 82),(R Z4438 u26 26),(R Z7311 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1918 u117 117),(R Z5082 u107 107),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z5679,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z287,Z3830,(R Z6887 u82 82),Z287⟩,⟨Z1352,Z4638,(R (R (R Z7436 u13 13) u77 77) u89 89),Z1352⟩,⟨(R u48 Z2044 48),Z5232,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2975,(R Z5862 u107 107),Z2975,Z2975⟩⟩,⟨⟨(R (R Z483 u9 9) u26 26),Z4050,(R Z7039 u82 82),(R (R Z483 u9 9) u26 26)⟩,⟨(R u32 Z1534 32),Z4780,(R Z7547 u82 82),(R u32 Z1534 32)⟩,⟨Z2201,(R Z5384 u107 107),Z2201,Z2201⟩,⟨Z3147,Z6205,Z3147,Z3147⟩⟩,⟨⟨Z697,Z4220,(R (R Z7189 u13 13) u77 77),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4959,(R Z7784 u116 116),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2386 112),(R Z5516 u26 26),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z6398 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R Z6768 u89 89),(R u1 Z101 1)⟩,⟨(R u21 Z1105 21),Z4482,(R Z7350 u89 89),(R u21 Z1105 21)⟩,⟨Z1951,(R Z5117 u26 26),Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z5741 u107 107),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z3868,(R (R Z6937 u13 13) u77 77),Z320⟩,⟨Z1380,(R Z4690 u107 107),(R (R Z7454 u13 13) u77 77),Z1380⟩,⟨Z2083,Z5256,Z2083,Z2083⟩,⟨Z2998,(R (R Z5970 u13 13) u77 77),Z2998,Z2998⟩⟩,⟨⟨(R Z511 u66 66),Z4088,(R (R Z7075 u13 13) u77 77),(R Z511 u66 66)⟩,⟨(R u32 Z1575 32),Z4819,(R Z7599 u116 116),(R u32 Z1575 32)⟩,⟨(R u48 Z2253 48),(R Z5432 u26 26),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3190,(R Z6270 u116 116),Z3190,Z3190⟩⟩,⟨⟨Z749,Z4270,(R Z7212 u82 82),Z749⟩,⟨(R Z1762 u66 66),Z4995,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2411 48),(R Z5587 u26 26),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,Z6533,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3697,(R (R Z6791 u13 13) u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨(R u119 Z1184 119),Z4534,(R Z7377 u116 116),(R u119 Z1184 119)⟩,⟨Z1973,Z5155,Z1973,Z1973⟩,⟨(R u119 Z2822 119),Z5770,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z351 u67 67),Z3884,Z6961,(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z4734,(R (R Z7473 u13 13) u77 77),(R u32 Z1419 32)⟩,⟨Z2145,Z5289,Z2145,Z2145⟩,⟨(R Z3047 u115 115),Z6061,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z550,Z4134,(R Z7101 u116 116),Z550⟩,⟨(R u96 Z1607 96),Z4864,(R Z7700 u89 89),(R u96 Z1607 96)⟩,⟨(R Z2317 u13 13),Z5459,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨(R Z3235 u55 55),(R (R Z6312 u13 13) u77 77),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4330,Z7252,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z5034,Z1822,Z1822⟩,⟨(R u48 Z2471 48),(R Z5607 u26 26),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3464,(R Z6578 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z249,Z3756,Z6816,Z249⟩,⟨(R u32 Z1221 32),Z4578,(R (R (R Z7406 u13 13) u77 77) u82 82),(R u32 Z1221 32)⟩,⟨(R u119 Z2015 119),Z5192,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2870 119),Z5816,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z386,Z4008,Z7004,Z386⟩,⟨(R u21 Z1475 21),Z4758,(R (R (R Z7516 u82 82) u89 89) u116 116),(R u21 Z1475 21)⟩,⟨Z2172,(R Z5345 u26 26),Z2172,Z2172⟩,⟨Z3101,(R Z6114 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z594,Z4178,Z7149,Z594⟩,⟨(R u96 Z1646 96),Z4916,Z7743,(R u96 Z1646 96)⟩,⟨Z2348,(R Z5497 u107 107),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6332 u13 13) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4390,Z7285,(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1865 u116 116),Z5062,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2508 113),(R Z5633 u26 26),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3524,Z6636,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3618,Z6732,(R u1 Z40 1)⟩,⟨(R Z1040 u116 116),(R (R Z4448 u26 26) u107 107),(R Z7318 u82 82),(R Z1040 u116 116)⟩,⟨(R Z1923 u117 117),Z5090,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u51 Z2636 51),Z5704,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R Z294 u66 66),Z3847,Z6907,(R Z294 u66 66)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4654,(R (R (R Z7441 u13 13) u77 77) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2050 48),(R Z5237 u26 26),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z5867,Z2984,Z2984⟩⟩,⟨⟨Z489,Z4058,(R (R Z7053 u13 13) u77 77),Z489⟩,⟨(R u96 Z1548 96),Z4791,(R (R Z7556 u82 82) u116 116),(R u96 Z1548 96)⟩,⟨Z2206,(R Z5397 u107 107),Z2206,Z2206⟩,⟨(R Z3156 u117 117),(R Z6211 u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z717,(R Z4230 u107 107),(R (R Z7194 u13 13) u77 77),Z717⟩,⟨Z1727,Z4972,Z7798,Z1727⟩,⟨(R u112 Z2390 112),Z5534,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,Z6420,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z6773 u116 116),Z141⟩,⟨(R (R Z1142 u82 82) u85 85),Z4494,Z7355,(R (R Z1142 u82 82) u85 85)⟩,⟨Z1956,(R Z5122 u26 26),Z1956,Z1956⟩,⟨Z2773,Z5745,Z2773,Z2773⟩⟩,⟨⟨Z329,Z3872,(R (R Z6941 u13 13) u77 77),Z329⟩,⟨Z1396,Z4704,(R (R Z7459 u13 13) u77 77),Z1396⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5260,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3007 51),Z5996,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z519,(R Z4098 u107 107),(R (R Z7080 u13 13) u77 77),Z519⟩,⟨(R u32 Z1579 32),(R Z4833 u26 26),(R Z7612 u116 116),(R u32 Z1579 32)⟩,⟨(R u48 Z2260 48),(R Z5436 u26 26),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3201,Z6288,Z3201,Z3201⟩⟩,⟨⟨(R Z772 u77 77),Z4286,Z7220,(R Z772 u77 77)⟩,⟨(R u51 Z1771 51),Z5001,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2435 112),(R Z5591 u26 26),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,Z6543,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z194,Z3704,(R Z6797 u82 82),Z194⟩,⟨(R u119 Z1194 119),Z4546,(R Z7383 u116 116),(R u119 Z1194 119)⟩,⟨Z1977,Z5164,Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5781,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z356,Z3976,(R Z6984 u89 89),Z356⟩,⟨(R u32 Z1432 32),Z4740,(R (R (R Z7478 u13 13) u77 77) u116 116),(R u32 Z1432 32)⟩,⟨Z2158,Z5307,Z2158,Z2158⟩,⟨Z3052,Z6073,Z3052,Z3052⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4146,(R Z7125 u89 89),(R (R Z563 u67 67) u107 107)⟩,⟨(R u32 Z1632 32),Z4900,(R Z7710 u89 89),(R u32 Z1632 32)⟩,⟨Z2327,Z5466,Z2327,Z2327⟩,⟨Z3250,(R (R Z6316 u13 13) u77 77),Z3250,Z3250⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z4346 u107 107),Z7258,(R (R Z906 u17 17) u50 50)⟩,⟨Z1834,Z5038,Z1834,Z1834⟩,⟨(R u112 Z2475 112),(R Z5615 u26 26),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3489,Z6600,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z262,Z3761,(R Z6837 u89 89),Z262⟩,⟨(R u96 Z1236 96),Z4594,(R (R (R Z7412 u13 13) u77 77) u89 89),(R u96 Z1236 96)⟩,⟨(R u119 Z2019 119),Z5212,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2924 113),(R Z5838 u107 107),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z398,Z4016,Z7011,Z398⟩,⟨(R Z1489 u13 13),Z4763,(R Z7523 u82 82),(R Z1489 u13 13)⟩,⟨Z2180,Z5354,Z2180,Z2180⟩,⟨Z3108,(R Z6146 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z605,Z4194,(R Z7162 u116 116),Z605⟩,⟨(R u96 Z1650 96),Z4926,Z7752,(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z5502,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,(R (R Z6344 u13 13) u77 77),Z3318,Z3318⟩⟩,⟨⟨Z990,Z4406,(R (R Z7297 u13 13) u77 77),Z990⟩,⟨(R Z1869 u116 116),Z5066,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2519 113),(R (R Z5639 u26 26) u107 107),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,(R Z6665 u116 116),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3559,Z6688,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1005,(R Z4424 u26 26),(R (R Z7302 u13 13) u77 77),Z1005⟩,⟨(R (R Z1892 u33 33) u53 53),Z5071,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),(R Z5649 u26 26),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3813,(R Z6850 u116 116),Z270⟩,⟨(R u96 Z1245 96),Z4606,(R (R (R Z7417 u13 13) u77 77) u116 116),(R u96 Z1245 96)⟩,⟨Z2025,Z5224,Z2025,Z2025⟩,⟨(R Z2942 u89 89),Z5848,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u65 Z441 65),Z4030,(R Z7024 u116 116),(R u65 Z441 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4773,(R Z7531 u82 82),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2185,Z5372,Z2185,Z2185⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6175 u13 13) u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z616,(R Z4204 u26 26),Z7179,Z616⟩,⟨(R u96 Z1655 96),Z4935,Z7771,(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),Z5507,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,(R Z6366 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z6750 u82 82),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z4462 u26 26),Z7330,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1934,(R Z5096 u107 107),Z1934,Z1934⟩,⟨Z2647,Z5720,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3859,(R (R Z6917 u13 13) u77 77),Z300⟩,⟨Z1371,Z4672,(R (R Z7446 u13 13) u77 77),Z1371⟩,⟨(R u112 Z2067 112),(R Z5243 u26 26),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,(R (R Z5895 u13 13) u77 77),Z2990,Z2990⟩⟩,⟨⟨Z498,(R Z4070 u26 26),Z7066,Z498⟩,⟨(R u96 Z1559 96),Z4804,(R Z7580 u89 89),(R u96 Z1559 96)⟩,⟨Z2212,Z5410,Z2212,Z2212⟩,⟨Z3165,Z6241,Z3165,Z3165⟩⟩,⟨⟨Z723,Z4242,(R (R Z7200 u13 13) u77 77),Z723⟩,⟨Z1749,(R Z4984 u26 26),(R Z7820 u116 116),Z1749⟩,⟨(R u48 Z2404 48),Z5541,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,(R Z6498 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3674,(R (R Z6783 u13 13) u77 77),Z161⟩,⟨(R Z1147 u82 82),Z4512,(R Z7364 u116 116),(R Z1147 u82 82)⟩,⟨Z1966,Z5137,Z1966,Z1966⟩,⟨Z2780,Z5750,Z2780,Z2780⟩⟩,⟨⟨Z340,Z3877,(R (R Z6948 u82 82) u89 89),Z340⟩,⟨(R Z1408 u89 89),Z4718,(R (R Z7465 u13 13) u77 77),(R Z1408 u89 89)⟩,⟨(R Z2133 u107 107),Z5266,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3018,Z6029,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4114,(R Z7087 u82 82),Z531⟩,⟨(R u96 Z1600 96),Z4854,Z7630,(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R Z5441 u26 26),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R (R Z6298 u13 13) u77 77),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4306,(R Z7239 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1812 u107 107) u115 115),(R Z5015 u107 107),(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u48 Z2460 48),(R Z5599 u26 26),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3454,Z6562,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3719,(R Z6807 u89 89),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z4560,(R (R (R Z7398 u13 13) u77 77) u82 82),(R u32 Z1209 32)⟩,⟨Z2004,Z5176,Z2004,Z2004⟩,⟨Z2852,Z5797,Z2852,Z2852⟩⟩,⟨⟨Z375,Z3986,Z6993,Z375⟩,⟨(R u96 Z1450 96),(R Z4745 u107 107),(R (R Z7487 u13 13) u77 77),(R u96 Z1450 96)⟩,⟨Z2165,(R Z5314 u26 26),Z2165,Z2165⟩,⟨Z3078,Z6083,Z3078,Z3078⟩⟩,⟨⟨Z580,Z4156,Z7140,Z580⟩,⟨(R u32 Z1638 32),(R Z4908 u26 26),(R Z7730 u89 89),(R u32 Z1638 32)⟩,⟨Z2338,Z5479,Z2338,Z2338⟩,⟨Z3260,(R (R Z6321 u13 13) u77 77),Z3260,Z3260⟩⟩,⟨⟨(R u51 Z943 51),Z4366,Z7267,(R u51 Z943 51)⟩,⟨Z1845,Z5052,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R Z5623 u26 26),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,Z6624,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R Z6717 u82 82),(R u65 Z31 65)⟩,⟨Z1015,(R Z4432 u26 26),(R Z7307 u82 82),Z1015⟩,⟨Z1899,Z5079,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2579 49) 51),Z5665,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z281,Z3827,(R Z6872 u116 116),Z281⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57),Z4624,(R (R Z7422 u13 13) u77 77),(R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57)⟩,⟨(R u48 Z2038 48),Z5228,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2970 u26 26) u50 50) u57 57),(R Z5856 u107 107),(R (R (R Z2970 u26 26) u50 50) u57 57),(R (R (R Z2970 u26 26) u50 50) u57 57)⟩⟩,⟨⟨Z470,Z4042,Z7030,Z470⟩,⟨(R u32 Z1522 32),Z4777,(R Z7537 u82 82),(R u32 Z1522 32)⟩,⟨Z2192,Z5380,Z2192,Z2192⟩,⟨Z3137,Z6193,Z3137,Z3137⟩⟩,⟨⟨(R Z693 u13 13),Z4214,Z7185,(R Z693 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4953 u26 26),Z7779,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),(R Z5512 u26 26),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,(R (R Z6380 u82 82) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R (R Z6764 u13 13) u77 77),(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),Z4470,(R Z7346 u89 89),(R u21 Z1100 21)⟩,⟨Z1945,Z5104,Z1945,Z1945⟩,⟨Z2749,Z5733,Z2749,Z2749⟩⟩,⟨⟨Z308,Z3863,(R (R (R Z6932 u13 13) u77 77) u82 82),Z308⟩,⟨Z1375,(R Z4682 u107 107),(R (R Z7451 u13 13) u77 77),Z1375⟩,⟨(R u112 Z2074 112),Z5248,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,Z5956,Z2995,Z2995⟩⟩,⟨⟨(R Z507 u66 66),Z4080,(R (R Z7072 u13 13) u77 77),(R Z507 u66 66)⟩,⟨Z1572,Z4811,(R Z7591 u116 116),Z1572⟩,⟨(R u48 Z2247 48),Z5417,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,Z6256,Z3182,Z3182⟩⟩,⟨⟨(R Z746 u13 13),(R Z4262 u26 26),(R Z7206 u82 82),(R Z746 u13 13)⟩,⟨Z1759,(R Z4990 u26 26),Z1759,Z1759⟩,⟨(R u48 Z2408 48),Z5582,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3418,(R (R Z6512 u89 89) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z186,Z3683,(R (R (R Z6787 u13 13) u77 77) u116 116),Z186⟩,⟨(R u21 Z1160 21),Z4522,Z7369,(R u21 Z1160 21)⟩,⟨Z1970,Z5150,Z1970,Z1970⟩,⟨(R Z2784 u117 117),Z5761,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z3881,(R Z6954 u82 82),(R Z347 u67 67)⟩,⟨(R Z1412 u89 89),Z4730,(R (R Z7469 u13 13) u77 77),(R Z1412 u89 89)⟩,⟨Z2139,(R Z5271 u107 107),Z2139,Z2139⟩,⟨Z3032,(R (R Z6044 u13 13) u77 77),Z3032,Z3032⟩⟩,⟨⟨(R Z538 u9 9),Z4124,(R Z7093 u82 82),(R Z538 u9 9)⟩,⟨(R u96 Z1604 96),Z4860,(R Z7692 u89 89),(R u96 Z1604 96)⟩,⟨Z2295,Z5453,Z2295,Z2295⟩,⟨(R Z3232 u55 55),(R (R Z6309 u13 13) u77 77),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4320 u26 26),Z7248,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,Z5029,Z1819,Z1819⟩,⟨(R u48 Z2465 48),(R Z5603 u26 26),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,Z6573,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3735,Z6811,(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z4570,(R (R (R Z7403 u13 13) u77 77) u82 82),(R u32 Z1216 32)⟩,⟨Z2010,Z5188,Z2010,Z2010⟩,⟨(R Z2865 u55 55),Z5810,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z380,(R Z4000 u26 26),Z6998,Z380⟩,⟨(R u96 Z1457 96),Z4753,(R (R Z7495 u82 82) u116 116),(R u96 Z1457 96)⟩,⟨Z2169,(R Z5340 u26 26),Z2169,Z2169⟩,⟨Z3094,Z6108,Z3094,Z3094⟩⟩,⟨⟨Z590,(R Z4166 u107 107),Z7145,Z590⟩,⟨(R u96 Z1643 96),Z4913,Z7739,(R u96 Z1643 96)⟩,⟨(R Z2345 u77 77),Z5493,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u51 Z956 51),Z4382,(R Z7280 u116 116),(R u51 Z956 51)⟩,⟨Z1853,Z5058,Z1853,Z1853⟩,⟨(R u112 Z2484 112),(R Z5630 u26 26),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R Z6632 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R Z6725 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4442 u26 26),(R Z7313 u82 82),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1919,Z5086,Z1919,Z1919⟩,⟨(R u51 Z2633 51),Z5680,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z288,Z3831,Z6896,Z288⟩,⟨(R (R Z1354 u82 82) u89 89),Z4642,(R (R (R Z7437 u13 13) u77 77) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2045 48),Z5233,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,Z5864,Z2978,Z2978⟩⟩,⟨⟨(R (R Z484 u9 9) u26 26),Z4052,Z7040,(R (R Z484 u9 9) u26 26)⟩,⟨(R u32 Z1535 32),Z4781,(R Z7549 u82 82),(R u32 Z1535 32)⟩,⟨Z2203,Z5389,Z2203,Z2203⟩,⟨(R Z3152 u117 117),Z6206,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z714,Z4222,(R (R (R Z7191 u13 13) u77 77) u89 89),Z714⟩,⟨Z1712,(R Z4960 u107 107),(R Z7785 u116 116),Z1712⟩,⟨(R u112 Z2387 112),(R Z5519 u26 26),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,(R Z6400 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3658,Z6769,(R u1 Z102 1)⟩,⟨Z1114,Z4484,(R Z7351 u89 89),Z1114⟩,⟨Z1953,(R Z5118 u26 26),Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z5742 u107 107),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z323,Z3869,(R (R Z6938 u13 13) u77 77),Z323⟩,⟨Z1385,Z4694,(R (R (R Z7455 u13 13) u77 77) u116 116),Z1385⟩,⟨Z2084,Z5257,Z2084,Z2084⟩,⟨Z2999,(R Z5974 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4090,(R (R (R Z7076 u13 13) u77 77) u116 116),Z512⟩,⟨(R u32 Z1576 32),(R Z4827 u26 26),Z7603,(R u32 Z1576 32)⟩,⟨(R u48 Z2254 48),(R Z5433 u26 26),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,(R Z6272 u116 116),Z3191,Z3191⟩⟩,⟨⟨Z768,Z4274,Z7217,Z768⟩,⟨(R Z1763 u66 66),(R Z4996 u107 107),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2429 112),(R Z5588 u26 26),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z6534,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3699,(R (R Z6792 u13 13) u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨Z1191,Z4536,Z7378,Z1191⟩,⟨Z1974,Z5158,Z1974,Z1974⟩,⟨(R u119 Z2823 119),Z5772,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z352 u67 67),Z3885,(R Z6965 u116 116),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z4736,(R (R (R Z7474 u13 13) u77 77) u116 116),(R u32 Z1420 32)⟩,⟨Z2146,Z5296,Z2146,Z2146⟩,⟨(R (R Z3049 u107 107) u115 115),Z6063,(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨(R Z559 u67 67),(R Z4138 u26 26),(R Z7119 u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1608 96),Z4875,(R Z7703 u89 89),(R u96 Z1608 96)⟩,⟨(R Z2318 u13 13),Z5460,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3236 u55 55),(R (R Z6313 u13 13) u77 77),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,Z7254,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z5035,Z1824,Z1824⟩,⟨(R u112 Z2472 112),(R Z5610 u26 26),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,(R Z6580 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z256,Z3758,Z6817,Z256⟩,⟨(R u96 Z1229 96),Z4582,(R (R (R Z7408 u13 13) u77 77) u82 82),(R u96 Z1229 96)⟩,⟨Z2016,(R Z5195 u26 26),Z2016,Z2016⟩,⟨(R u119 Z2876 119),Z5819,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z389,Z4010,Z7007,Z389⟩,⟨(R u21 Z1477 21),Z4760,(R (R Z7517 u82 82) u89 89),(R u21 Z1477 21)⟩,⟨Z2176,(R (R Z5346 u26 26) u107 107),Z2176,Z2176⟩,⟨(R Z3103 u116 116),Z6120,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z595,Z4182,(R Z7152 u116 116),Z595⟩,⟨(R u96 Z1647 96),Z4922,Z7745,(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),(R Z5498 u107 107),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6338 u13 13) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z4398 u107 107),(R (R (R Z7293 u13 13) u77 77) u82 82),(R (R Z986 u67 67) u115 115)⟩,⟨Z1866,Z5063,Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R Z5636 u26 26),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,Z6641,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z6733 u13 13) u77 77),(R u1 Z41 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4450 u26 26),Z7323,(R (R Z1041 u82 82) u116 116)⟩,⟨Z1924,Z5091,Z1924,Z1924⟩,⟨(R u51 Z2637 51),Z5706,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R Z295 u66 66),Z3848,Z6909,(R Z295 u66 66)⟩,⟨(R (R Z1358 u82 82) u89 89),Z4656,(R (R (R Z7442 u13 13) u77 77) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2058 112),(R Z5238 u26 26),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z5868,Z2985,Z2985⟩⟩,⟨⟨Z491,Z4062,(R Z7054 u82 82),Z491⟩,⟨(R u96 Z1549 96),(R Z4793 u107 107),(R Z7560 u82 82),(R u96 Z1549 96)⟩,⟨Z2208,Z5401,Z2208,Z2208⟩,⟨(R Z3157 u117 117),Z6221,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z718 u77 77),Z4234,(R (R Z7195 u13 13) u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z4979 u26 26),Z7801,(R (R Z1733 u33 33) u50 50)⟩,⟨Z2399,Z5537,Z2399,Z2399⟩,⟨Z3372,Z6422,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z146,Z3666,Z6777,Z146⟩,⟨(R (R Z1143 u82 82) u85 85),Z4498,(R Z7356 u116 116),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1957,(R Z5125 u26 26),Z1957,Z1957⟩,⟨Z2774,Z5746,Z2774,Z2774⟩⟩,⟨⟨Z330,Z3873,(R (R Z6943 u13 13) u77 77),Z330⟩,⟨Z1404,Z4706,(R (R Z7460 u13 13) u77 77),Z1404⟩,⟨Z2116,Z5261,Z2116,Z2116⟩,⟨(R u51 Z3008 51),Z5998,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z520,Z4102,(R (R Z7081 u13 13) u77 77),Z520⟩,⟨(R u32 Z1580 32),(R Z4837 u26 26),Z7615,(R u32 Z1580 32)⟩,⟨(R u48 Z2261 48),(R (R Z5437 u26 26) u107 107),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3202,(R (R (R Z6293 u13 13) u77 77) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R Z773 u77 77),(R Z4290 u107 107),(R Z7221 u116 116),(R Z773 u77 77)⟩,⟨(R u51 Z1773 51),Z5007,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2436 112),(R (R Z5592 u26 26) u107 107),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R Z6546 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3706,(R Z6799 u82 82),(R u1 Z195 1)⟩,⟨(R Z1195 u85 85),Z4550,(R Z7385 u116 116),(R Z1195 u85 85)⟩,⟨Z1990,Z5168,Z1990,Z1990⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5782,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z357,Z3978,(R (R Z6986 u89 89) u116 116),Z357⟩,⟨(R u96 Z1440 96),Z4741,(R (R Z7480 u13 13) u77 77),(R u96 Z1440 96)⟩,⟨Z2159,Z5308,Z2159,Z2159⟩,⟨Z3054,Z6074,Z3054,Z3054⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4148,(R Z7126 u89 89),(R (R Z564 u67 67) u107 107)⟩,⟨(R u32 Z1633 32),Z4903,(R (R Z7712 u89 89) u116 116),(R u32 Z1633 32)⟩,⟨Z2329,Z5468,Z2329,Z2329⟩,⟨(R u119 Z3251 119),(R (R Z6317 u13 13) u77 77),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u26 26) u50 50),Z4350,(R Z7259 u116 116),(R (R (R Z907 u17 17) u26 26) u50 50)⟩,⟨Z1839,Z5040,Z1839,Z1839⟩,⟨(R u112 Z2476 112),(R Z5616 u26 26),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3491,Z6602,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z263,Z3762,Z6839,Z263⟩,⟨(R u96 Z1238 96),Z4596,(R (R Z7413 u13 13) u77 77),(R u96 Z1238 96)⟩,⟨(R u119 Z2020 119),Z5213,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2927 113),(R Z5839 u107 107),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z4018,Z7013,Z403⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4767,(R Z7524 u82 82),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2181,(R Z5357 u107 107),Z2181,Z2181⟩,⟨Z3109,(R Z6148 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z606,Z4196,Z7170,Z606⟩,⟨(R u96 Z1651 96),Z4929,(R Z7756 u116 116),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z5503,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,(R (R Z6346 u13 13) u77 77),Z3319,Z3319⟩⟩,⟨⟨Z991,Z4410,(R (R Z7298 u13 13) u77 77),Z991⟩,⟨(R Z1870 u116 116),(R Z5067 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2520 113),(R (R Z5641 u26 26) u107 107),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3543,(R Z6668 u116 116),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3560,Z6702,(R u65 Z28 65)⟩,⟨Z1008,(R Z4426 u26 26),(R (R Z7304 u13 13) u77 77),Z1008⟩,⟨(R (R Z1894 u33 33) u53 53),Z5072,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z5652 u26 26),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z275,Z3816,Z6854,Z275⟩,⟨(R u96 Z1247 96),Z4610,(R (R Z7418 u13 13) u77 77),(R u96 Z1247 96)⟩,⟨Z2030,Z5225,Z2030,Z2030⟩,⟨Z2946,Z5849,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R Z7025 u116 116),(R u65 Z447 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4774,(R Z7532 u82 82),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2186,Z5374,Z2186,Z2186⟩,⟨Z3132,(R Z6178 u82 82),Z3132,Z3132⟩⟩,⟨⟨Z617,Z4206,Z7181,Z617⟩,⟨(R u96 Z1656 96),(R Z4939 u26 26),Z7773,(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z5508,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z6368 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z6751,(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z4464 u26 26),(R Z7343 u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1936,Z5097,Z1936,Z1936⟩,⟨Z2648,Z5723,Z2648,Z2648⟩⟩,⟨⟨Z302,Z3860,Z6923,Z302⟩,⟨Z1372,(R Z4674 u107 107),(R (R (R Z7447 u13 13) u77 77) u116 116),Z1372⟩,⟨(R u112 Z2070 112),(R Z5245 u26 26),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z5926,Z2991,Z2991⟩⟩,⟨⟨Z501,(R Z4072 u26 26),(R (R (R Z7068 u13 13) u77 77) u82 82),Z501⟩,⟨(R u96 Z1560 96),Z4806,(R (R Z7582 u89 89) u116 116),(R u96 Z1560 96)⟩,⟨Z2214,Z5411,Z2214,Z2214⟩,⟨Z3179,Z6244,Z3179,Z3179⟩⟩,⟨⟨Z724,Z4246,(R (R Z7201 u13 13) u77 77),Z724⟩,⟨Z1750,(R (R Z4985 u26 26) u107 107),(R Z7821 u116 116),Z1750⟩,⟨(R u48 Z2405 48),Z5543,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,(R Z6500 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z165,Z3675,(R (R Z6784 u13 13) u77 77),Z165⟩,⟨Z1148,Z4514,Z7365,Z1148⟩,⟨Z1967,Z5139,Z1967,Z1967⟩,⟨(R Z2781 u117 117),Z5751,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z341,Z3878,(R Z6949 u82 82),Z341⟩,⟨(R Z1409 u89 89),Z4720,(R (R Z7466 u13 13) u77 77),(R Z1409 u89 89)⟩,⟨Z2134,Z5267,Z2134,Z2134⟩,⟨(R u51 Z3019 51),Z6037,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z532,Z4116,(R (R Z7089 u82 82) u116 116),Z532⟩,⟨(R u96 Z1601 96),Z4855,(R Z7688 u89 89),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R Z5442 u26 26),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3208,(R (R Z6299 u13 13) u77 77),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4310,(R Z7241 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z5017,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u48 Z2461 48),(R Z5600 u26 26),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,Z6568,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3721,Z6808,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1210 32),Z4562,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),(R u32 Z1210 32)⟩,⟨(R u119 Z2006 119),Z5177,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2861 u55 55),Z5800,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z377,Z3990,Z6994,Z377⟩,⟨(R u96 Z1451 96),Z4749,(R (R Z7488 u13 13) u77 77),(R u96 Z1451 96)⟩,⟨Z2166,Z5320,Z2166,Z2166⟩,⟨Z3081,Z6084,Z3081,Z3081⟩⟩,⟨⟨Z581,Z4158,Z7142,Z581⟩,⟨(R u32 Z1639 32),Z4910,Z7734,(R u32 Z1639 32)⟩,⟨Z2342,Z5480,Z2342,Z2342⟩,⟨Z3264,(R (R Z6322 u13 13) u77 77),Z3264,Z3264⟩⟩,⟨⟨(R u51 Z945 51),(R Z4370 u26 26),(R Z7272 u116 116),(R u51 Z945 51)⟩,⟨Z1846,Z5053,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R Z5624 u26 26),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3514,Z6628,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,Z6718,(R u65 Z32 65)⟩,⟨Z1021,(R Z4434 u26 26),(R (R Z7309 u82 82) u89 89),Z1021⟩,⟨Z1901,Z5080,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z5666 u107 107),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z282,Z3828,(R Z6873 u116 116),Z282⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z4626 u107 107),(R (R (R Z7434 u13 13) u77 77) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5230,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2971 u26 26) u50 50) u57 57),(R Z5858 u107 107),(R (R (R Z2971 u26 26) u50 50) u57 57),(R (R (R Z2971 u26 26) u50 50) u57 57)⟩⟩,⟨⟨Z472,Z4044,Z7035,Z472⟩,⟨(R u32 Z1523 32),(R Z4778 u107 107),(R Z7541 u82 82),(R u32 Z1523 32)⟩,⟨Z2199,Z5381,Z2199,Z2199⟩,⟨Z3138,Z6198,Z3138,Z3138⟩⟩,⟨⟨(R Z694 u13 13),Z4216,Z7186,(R Z694 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4954,Z7780,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),(R Z5514 u26 26),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R Z6384 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,(R Z6765 u82 82),(R u1 Z99 1)⟩,⟨(R u21 Z1101 21),Z4474,(R (R Z7347 u89 89) u116 116),(R u21 Z1101 21)⟩,⟨Z1948,(R Z5115 u26 26),Z1948,Z1948⟩,⟨Z2750,Z5737,Z2750,Z2750⟩⟩,⟨⟨Z309,Z3864,(R (R (R Z6935 u13 13) u77 77) u89 89),Z309⟩,⟨Z1376,(R Z4686 u107 107),(R (R Z7452 u13 13) u77 77),Z1376⟩,⟨(R u112 Z2076 112),Z5251,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,Z5958,Z2996,Z2996⟩⟩,⟨⟨(R Z509 u66 66),Z4082,(R (R Z7073 u13 13) u77 77),(R Z509 u66 66)⟩,⟨(R u32 Z1573 32),Z4812,Z7594,(R u32 Z1573 32)⟩,⟨(R u48 Z2248 48),(R Z5418 u26 26),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,Z6260,Z3184,Z3184⟩⟩,⟨⟨(R Z747 u13 13),(R Z4264 u26 26),(R Z7208 u82 82),(R Z747 u13 13)⟩,⟨(R Z1760 u66 66),Z4992,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2409 48),Z5583,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3420,(R Z6516 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z187,Z3684,(R (R Z6788 u13 13) u77 77),Z187⟩,⟨(R Z1173 u55 55),Z4526,(R Z7371 u116 116),(R Z1173 u55 55)⟩,⟨Z1971,(R Z5151 u107 107),Z1971,Z1971⟩,⟨(R Z2785 u117 117),Z5764,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z3882,(R Z6957 u82 82),(R Z348 u67 67)⟩,⟨Z1413,Z4732,(R (R Z7471 u13 13) u77 77),Z1413⟩,⟨Z2141,Z5273,Z2141,Z2141⟩,⟨Z3038,(R Z6046 u82 82),Z3038,Z3038⟩⟩,⟨⟨Z541,Z4126,(R Z7096 u89 89),Z541⟩,⟨(R u96 Z1605 96),Z4861,(R Z7697 u89 89),(R u96 Z1605 96)⟩,⟨Z2306,Z5454,Z2306,Z2306⟩,⟨(R Z3233 u55 55),(R (R Z6310 u13 13) u77 77),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4322,Z7250,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,(R Z5030 u107 107),Z1820,Z1820⟩,⟨(R u48 Z2467 48),(R Z5605 u26 26),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3462,Z6574,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3739,(R Z6812 u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1218 32),Z4574,(R (R (R Z7404 u13 13) u77 77) u82 82),(R u32 Z1218 32)⟩,⟨(R u119 Z2013 119),Z5189,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2866,Z5813,Z2866,Z2866⟩⟩,⟨⟨Z383,Z4002,Z7000,Z383⟩,⟨(R u96 Z1458 96),Z4754,(R Z7499 u82 82),(R u96 Z1458 96)⟩,⟨Z2170,(R Z5342 u26 26),Z2170,Z2170⟩,⟨(R Z3099 u116 116),(R (R Z6110 u13 13) u77 77),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z591,Z4170,(R Z7146 u116 116),Z591⟩,⟨(R u96 Z1644 96),Z4914,Z7740,(R u96 Z1644 96)⟩,⟨(R Z2346 u77 77),(R Z5494 u107 107),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6329 u13 13) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4386,(R Z7281 u116 116),Z967⟩,⟨Z1857,Z5059,Z1857,Z1857⟩,⟨(R u112 Z2485 112),(R Z5631 u26 26),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,Z6633,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,Z6726,(R u1 Z38 1)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4444 u26 26),(R (R Z7314 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1920 u117 117),Z5087,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u51 Z2634 51),Z5692,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z289,Z3832,(R (R Z6902 u13 13) u77 77),Z289⟩,⟨(R (R Z1355 u82 82) u89 89),Z4646,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2047 48),(R Z5235 u26 26),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,Z5865,Z2979,Z2979⟩⟩,⟨⟨Z486,Z4054,Z7044,Z486⟩,⟨(R u96 Z1546 96),Z4782,(R Z7550 u82 82),(R u96 Z1546 96)⟩,⟨Z2204,Z5393,Z2204,Z2204⟩,⟨(R Z3153 u117 117),Z6207,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z715,Z4226,(R (R Z7192 u13 13) u77 77),Z715⟩,⟨Z1723,(R Z4966 u26 26),Z7789,Z1723⟩,⟨(R u112 Z2388 112),(R Z5520 u26 26),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,Z6416,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3660,Z6770,(R u1 Z103 1)⟩,⟨Z1137,Z4486,(R Z7352 u89 89),Z1137⟩,⟨Z1954,(R Z5120 u26 26),Z1954,Z1954⟩,⟨Z2771,Z5743,Z2771,Z2771⟩⟩,⟨⟨Z326,Z3870,(R (R Z6939 u13 13) u77 77),Z326⟩,⟨Z1394,Z4698,(R (R Z7456 u13 13) u77 77),Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5258,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z5992,Z3005,Z3005⟩⟩,⟨⟨Z517,Z4092,(R (R Z7077 u13 13) u77 77),Z517⟩,⟨(R u32 Z1577 32),(R Z4828 u26 26),Z7605,(R u32 Z1577 32)⟩,⟨(R u48 Z2255 48),(R Z5434 u26 26),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3192,Z6276,Z3192,Z3192⟩⟩,⟨⟨Z770,Z4278,Z7218,Z770⟩,⟨Z1765,Z4997,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z5589 u26 26),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,Z6536,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3701,(R (R Z6795 u82 82) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u119 Z1192 119),Z4538,Z7380,(R u119 Z1192 119)⟩,⟨Z1975,Z5160,Z1975,Z1975⟩,⟨(R u119 Z2833 119),(R Z5775 u107 107),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z353,Z3886,Z6966,Z353⟩,⟨(R u32 Z1430 32),Z4737,(R (R (R Z7476 u13 13) u77 77) u116 116),(R u32 Z1430 32)⟩,⟨Z2156,Z5303,Z2156,Z2156⟩,⟨(R (R Z3050 u107 107) u115 115),Z6066,(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),(R Z4140 u26 26),(R Z7120 u89 89),(R (R Z560 u67 67) u107 107)⟩,⟨(R u32 Z1628 32),Z4885,(R (R Z7706 u89 89) u116 116),(R u32 Z1628 32)⟩,⟨(R Z2319 u13 13),Z5462,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u119 Z3248 119),(R (R Z6314 u13 13) u77 77),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z895,Z4338,Z7256,Z895⟩,⟨Z1828,(R Z5036 u107 107),Z1828,Z1828⟩,⟨(R u112 Z2473 112),(R (R Z5611 u26 26) u107 107),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,Z6584,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z258,Z3759,(R Z6830 u89 89),Z258⟩,⟨(R u96 Z1232 96),Z4584,(R (R (R Z7409 u13 13) u77 77) u82 82),(R u96 Z1232 96)⟩,⟨(R u119 Z2017 119),(R Z5209 u26 26),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2892 u116 116),Z5833,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z391,Z4012,Z7009,Z391⟩,⟨(R u21 Z1481 21),Z4761,(R (R Z7520 u82 82) u89 89),(R u21 Z1481 21)⟩,⟨Z2177,(R Z5347 u26 26),Z2177,Z2177⟩,⟨(R Z3104 u116 116),Z6129,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z600,Z4186,(R Z7160 u116 116),Z600⟩,⟨(R u96 Z1648 96),Z4923,Z7747,(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z5499,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6340 u13 13) u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4402,(R (R Z7294 u13 13) u77 77),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1867 u116 116),Z5064,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2510 113),(R Z5637 u26 26),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,Z6646,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,Z6739,(R u1 Z42 1)⟩,⟨(R u21 Z1044 21),(R Z4452 u26 26),Z7324,(R u21 Z1044 21)⟩,⟨Z1925,Z5092,Z1925,Z1925⟩,⟨(R u51 Z2638 51),Z5707,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨(R Z296 u66 66),Z3849,(R Z6911 u116 116),(R Z296 u66 66)⟩,⟨(R Z1359 u82 82),Z4658,(R (R (R Z7443 u13 13) u77 77) u89 89),(R Z1359 u82 82)⟩,⟨(R u112 Z2061 112),(R Z5239 u26 26),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2986,Z5870,Z2986,Z2986⟩⟩,⟨⟨Z492,Z4064,Z7055,Z492⟩,⟨(R u96 Z1556 96),Z4797,(R Z7564 u82 82),(R u96 Z1556 96)⟩,⟨Z2209,(R Z5403 u107 107),Z2209,Z2209⟩,⟨Z3158,Z6226,Z3158,Z3158⟩⟩,⟨⟨(R Z719 u77 77),Z4236,(R (R (R Z7196 u13 13) u77 77) u116 116),(R Z719 u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z4980 u26 26),Z7802,(R (R Z1735 u33 33) u50 50)⟩,⟨Z2401,Z5538,Z2401,Z2401⟩,⟨Z3384,(R Z6426 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3668,(R (R (R Z6779 u13 13) u77 77) u82 82),Z158⟩,⟨(R (R Z1144 u82 82) u85 85),Z4502,Z7359,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1958,(R Z5126 u26 26),Z1958,Z1958⟩,⟨Z2775,Z5747,Z2775,Z2775⟩⟩,⟨⟨Z334,Z3874,(R (R Z6944 u13 13) u77 77),Z334⟩,⟨Z1405,Z4708,(R (R Z7461 u13 13) u77 77),Z1405⟩,⟨Z2128,(R Z5262 u107 107),Z2128,Z2128⟩,⟨Z3009,Z6004,Z3009,Z3009⟩⟩,⟨⟨Z522,Z4104,(R Z7082 u82 82),Z522⟩,⟨(R u32 Z1581 32),Z4848,Z7616,(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z5438 u26 26),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3203,(R (R (R Z6294 u13 13) u77 77) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R Z774 u77 77),Z4294,Z7224,(R Z774 u77 77)⟩,⟨(R u51 Z1775 51),Z5011,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2437 112),(R Z5596 u26 26),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R Z6548 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3708,(R (R Z6800 u82 82) u116 116),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1201,Z4554,(R Z7386 u116 116),Z1201⟩,⟨(R Z1998 u55 55),(R Z5172 u107 107),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z5784,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z360,Z3980,(R Z6987 u89 89),Z360⟩,⟨(R u96 Z1444 96),Z4742,(R (R Z7481 u13 13) u77 77),(R u96 Z1444 96)⟩,⟨Z2161,Z5309,Z2161,Z2161⟩,⟨Z3073,Z6076,Z3073,Z3073⟩⟩,⟨⟨Z565,Z4150,Z7134,Z565⟩,⟨(R u32 Z1634 32),Z4904,(R Z7716 u89 89),(R u32 Z1634 32)⟩,⟨Z2332,Z5474,Z2332,Z2332⟩,⟨(R u119 Z3252 119),(R (R Z6318 u13 13) u77 77),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u26 26) u50 50),Z4354,Z7262,(R (R (R Z908 u17 17) u26 26) u50 50)⟩,⟨Z1840,(R Z5043 u107 107),Z1840,Z1840⟩,⟨(R u112 Z2477 112),(R Z5618 u26 26),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3493,(R Z6606 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z265,Z3763,Z6841,Z265⟩,⟨(R u96 Z1241 96),(R Z4598 u107 107),(R (R Z7414 u13 13) u77 77),(R u96 Z1241 96)⟩,⟨Z2021,Z5215,Z2021,Z2021⟩,⟨(R u113 Z2930 113),(R Z5841 u107 107),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z4022,Z7015,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z4769,(R (R Z7525 u82 82) u116 116),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2182,Z5362,Z2182,Z2182⟩,⟨Z3115,Z6164,Z3115,Z3115⟩⟩,⟨⟨Z612,Z4198,(R (R Z7173 u13 13) u77 77),Z612⟩,⟨(R u96 Z1652 96),Z4930,(R Z7758 u116 116),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z5504,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,(R (R Z6348 u13 13) u77 77),Z3321,Z3321⟩⟩,⟨⟨Z992,Z4414,(R (R Z7299 u13 13) u77 77),Z992⟩,⟨Z1871,Z5068,Z1871,Z1871⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R Z5642 u26 26) u107 107),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3553,(R Z6672 u116 116),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39119 ok39119)
