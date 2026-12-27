import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s42104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 1107993270539960342) (lf 90117)) (node (lf 64325255864371) (lf 1080956280485314600) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 7896017206044386557996) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574799) (lf 141303082745894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1474712) (lf 3424597) (lf 9002956954059747770404) (lf 1474712)) (node (lf 12416639145) (lf 1144013272338382900) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 7379517383576880857140) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641074869) (lf 1157559260223012968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270361) (lf 3441021) (lf 1098986073164251186) (lf 270361)) (node (lf 1056831) (lf 136347495546947) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 9371927884122838220872) (lf 6241869909) (lf 6241869909)) (node (lf 139105067032763) (lf 891820487486259208) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7315234853) (lf 92369915805724) (lf 8560235114981610897478) (lf 7315234853)) (node (lf 128107668906121) (lf 9371756720948718764056) (lf 128107668906121) (lf 128107668906121)) (node (lf 1597603) (lf 1071934784021995534) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 9224173755661961019406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 9076897045045469675542) (lf 92919001391241)) (node (lf 16443154611) (lf 918828892922937388) (lf 16443154611) (lf 16443154611)) (node (lf 133605361361107) (lf 7896107278036934131756) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856946257) (lf 1157559256599134258) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782210711) (lf 3539297) (lf 1044932977064558630) (lf 118209782210711)) (node (lf 11585104751533025091634) (lf 1144021519950659638) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 7527109351664846848054) (lf 1777753) (lf 1777753)) (node (lf 1684415537923153974) (lf 5534662808028219293704) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 99517413531813) (lf 89619861569552) (lf 9076743938051301589042) (lf 99517413531813)) (node (lf 2105529) (lf 1144030862041055299) (lf 2105529) (lf 2105529)) (node (lf 1135028616763703500) (lf 1117024657037197390) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 68727329366109) (lf 8707809033486695284744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3154436111) (lf 119857706909724) (lf 9076743951245441122378) (lf 3154436111)) (node (lf 119860459299010) (lf 1080983764853276700) (lf 119860459299010) (lf 119860459299010)) (node (lf 66527500509225) (lf 1107967979624341526) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227913) (lf 8560199055398266290190) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1671340) (lf 3211591) (lf 7748434241857140441124) (lf 1671340)) (node (lf 30239992635415) (lf 1144008871808360492) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804051) (lf 9371927868729675431980) (lf 14832804051) (lf 14832804051)) (node (lf 132507057856721) (lf 141303217684590) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393353) (lf 3285391) (lf 945864778902454310) (lf 12416393353)) (node (lf 8389107765) (lf 954873077803057219) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 9371909859828724056118) (lf 16711885013) (lf 16711885013)) (node (lf 66528440295481) (lf 882787999463686152) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26940786663433) (lf 981891930814890000) (lf 1044946177378549834) (lf 26940786663433)) (node (lf 954875284611965122) (lf 1135026961187029059) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 9298276037806919712880) (lf 14967038111) (lf 14967038111)) (node (lf 69827243729007) (lf 7748308128972945932302) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3288719377) (lf 900809546275553310) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629963) (lf 7896026211044618059816) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664621220008) (lf 1157533966891794468) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3326231) (lf 6567779563046216957974) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11678236815) (lf 3375437) (lf 7453376408669798318116) (lf 11678236815)) (node (lf 9076653869361651925142) (lf 1135002774548742190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 900815588220796974) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 945866981079924810) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960966121102950414) (lf 3309943) (lf 1071984262045827110) (lf 10551960966121102950414)) (node (lf 4228309023) (lf 1080976071694614604) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 9298122885732774887482) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302006923448) (lf 801715503818391560) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1044936280432255140) (lf 819744752580083736) (lf 1126027463345782888) (lf 1044936280432255140)) (node (lf 12101532535098593321030) (lf 1144052854756982908) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810593) (lf 1157536164036034568) (lf 1810593) (lf 1810593)) (node (lf 9445881521099734106334) (lf 909805195020779534) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 16174686377) (lf 783718705078321192) (lf 16174686377) (lf 16174686377)) (node (lf 43435743043599) (lf 7896161319033439420456) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441399271468) (lf 141299189956646) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3490079) (lf 1107967979624382486) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1589410) (lf 3309867) (lf 8781541974282720559126) (lf 1589410)) (node (lf 11363464596172608782372) (lf 1134999476013858856) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432081) (lf 7379517379178834346028) (lf 14027432081) (lf 14027432081)) (node (lf 1648386740367253582) (lf 134148203528225) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 14228553880) (lf 3473751) (lf 8781695104366632828964) (lf 14228553880)) (node (lf 12416622745) (lf 100066497511478) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9297996781644673400884) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 1157555961956515948) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319057) (lf 3383707) (lf 7748524321546269409330) (lf 1319057)) (node (lf 401441) (lf 138551552344142) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 9298276015816687157320) (lf 6241820749) (lf 6241820749)) (node (lf 9372081034555501134042) (lf 1062957273326649352) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 130304007577765) (lf 98966985670684) (lf 9076743949046417866822) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 9371765728147973521432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 1157560353694859278) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 1044942875219787790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92369178460297) (lf 3391803) (lf 891802890870767652) (lf 92369178460297)) (node (lf 12685058213) (lf 963877534184423468) (lf 12685058213) (lf 12685058213)) (node (lf 1089990970954113218) (lf 7896125292435443646508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129722695729) (lf 108864805060641) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117659959279767) (lf 3260771) (lf 1107983372787269670) (lf 117659959279767)) (node (lf 12819325107) (lf 102265520767034) (lf 12819325107) (lf 12819325107)) (node (lf 5973401625) (lf 9150422830154240180278) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672215) (lf 882783601417109512) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026919682362613922) (lf 774708755769425936) (lf 9076870038840868192306) (lf 1026919682362613922)) (node (lf 1597507) (lf 1080981565829988419) (lf 1597507) (lf 1597507)) (node (lf 8523604059) (lf 9372081013107238862932) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792886373586534460) (lf 8781695088973470040072) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 61026049777679) (lf 138549404860444) (lf 9003056054142271029322) (lf 61026049777679)) (node (lf 1679437) (lf 8855355976573503766558) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 90168610832420) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244303) (lf 8707809036785230168078) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43432789811215) (lf 3342663) (lf 9002812838871671652388) (lf 43432789811215)) (node (lf 65425170161703) (lf 837765192699297838) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771141) (lf 9372062976718496792620) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464106941382832) (lf 141304022990970) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 1098987168514752550) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 1080973872671359048) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 7896107285733515526202) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 9076473698983914684424) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 57727649128485) (lf 1134996725959720976) (lf 1107996572161851466) (lf 57727649128485)) (node (lf 1630279) (lf 1117024657037197379) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 17248583713) (lf 778321) (lf 778321)) (node (lf 115457138711704186634747966) (lf 6567779558648170446862) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7583703085) (lf 954852741804097566) (lf 7583703085) (lf 7583703085)) (node (lf 14027432133) (lf 9371783751342576058408) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 1044925280483049505) (lf 16846282987) (lf 16846282987)) (node (lf 3490073) (lf 8560027923010472411158) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10035389090458612408328) (lf 3359055) (lf 9002902910864219226148) (lf 10035389090458612408328)) (node (lf 1515577) (lf 819754099167117364) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 1116988373153202222) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305913909) (lf 1157555959674814538) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 3449251) (lf 1099008059235991590) (lf 10671546511)) (node (lf 8523341855) (lf 1135019267223158860) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 9371927876426256826426) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979451) (lf 1044909887320277000) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8560118009301034107016) (lf 89620398850072) (lf 1126029662369038444) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 9150485859658302554128) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 1157562552315494408) (lf 1712289) (lf 1712289)) (node (lf 2105473) (lf 1071934784022036494) (lf 2105473) (lf 2105473))) (node (node (lf 1378133375436881971) (lf 837761900606865448) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61028197523471) (lf 9371909852132142661672) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 17248583718) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227941) (lf 7748434234160559046678) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 40133315338245) (lf 3457327) (lf 9076707893861119770646) (lf 40133315338245)) (node (lf 101716973740197) (lf 1144006672785104936) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080978823225868432) (lf 9371765739143089799212) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140203907735727) (lf 107764085956658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 3539291) (lf 9003074047650059616292) (lf 47832447000599)) (node (lf 16711622809) (lf 963877534855512118) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 9371846808334429126708) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298262528114529304756) (lf 1157559260625666158) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29140078370853) (lf 3506559) (lf 9076689894855773044786) (lf 29140078370853)) (node (lf 1564849) (lf 963886879429279828) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 8855401037858544992332) (lf 6241755165) (lf 6241755165)) (node (lf 9298289549712696230074) (lf 7453376393276635529224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15906218149) (lf 109964249595932) (lf 9003083073541012045894) (lf 15906218149)) (node (lf 50033081294923) (lf 7896107267041817853976) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676901) (lf 141297310810134) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1126007668512604174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3375425) (lf 1062939679260983332) (lf 900812294652559497)) (node (lf 9002857885867424759972) (lf 1080958479508570156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531274456747122770) (lf 9298077842039919706156) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 111225898279995991730552880) (lf 141300801765450) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84628054252200188107210760) (lf 3211625) (lf 115461874925606) (lf 84628054252200188107210760)) (node (lf 1126004373065261234) (lf 1080966176089964602) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901705) (lf 8043681236124437119030) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371822294) (lf 8559928836122088685576) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 161631296618535) (lf 837759150552727568) (lf 945864786552963142) (lf 161631296618535)) (node (lf 1614019) (lf 1144031964036055126) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 9150666042126304673878) (lf 6376054815) (lf 6376054815)) (node (lf 139105067180221) (lf 9076870015751124008968) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 104465417232526) (lf 139651063988252) (lf 9076870052035007725642) (lf 104465417232526)) (node (lf 12249124504285802504266) (lf 9150368779262130241576) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136905372803273) (lf 801730902282879012) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408145) (lf 8781695092272004923406) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9961593097067841052682) (lf 3457353) (lf 909834887874822180) (lf 9961593097067841052682)) (node (lf 135802102669491) (lf 107214061289518) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804037) (lf 819750794927980590) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 1157552660871446598) (lf 16443662547) (lf 16443662547))) (node (node (lf 14631256222) (lf 3506545) (lf 1044946171204288550) (lf 14631256222)) (node (lf 16980091061) (lf 1135017068199903304) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 9150503897146556252218) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775456473) (lf 7305649318299359805448) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 97318121808009) (lf 89620398440472) (lf 1071972173189333074) (lf 97318121808009)) (node (lf 1468220762355195970) (lf 1144046257687216240) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827037) (lf 1157515273314795528) (lf 1827037) (lf 1827037)) (node (lf 140204578889967) (lf 7748371179367729233934) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879702701) (lf 1080953531370700830) (lf 11879702701) (lf 11879702701)) (node (lf 15906480325) (lf 8043681228427855724584) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 1071946878649925665) (lf 1941613) (lf 1941613)) (node (lf 3440925) (lf 107762206162966) (lf 3440925) (lf 3440925)))) (node (node (node (lf 97316511015049) (lf 3539279) (lf 8560199067492894195748) (lf 97316511015049)) (node (lf 8120639543) (lf 98966985883700) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 9150548926545760272430) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675407238955171892) (lf 1044950569250865185) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14966579343) (lf 3187075) (lf 1108019656671526950) (lf 14966579343)) (node (lf 17114325179) (lf 1144026468625399884) (lf 17114325179) (lf 17114325179)) (node (lf 14967070923) (lf 9372062984415078187066) (lf 14967070923) (lf 14967070923)) (node (lf 1702428837122097210) (lf 882803392626704392) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 163831125229612) (lf 981874339165716504) (lf 1126035159927177334) (lf 163831125229612)) (node (lf 114912455614601) (lf 9371702677753190219800) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990885) (lf 141296773939214) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 882803393029357582) (lf 1056881) (lf 1056881))) (node (node (lf 102816619602099) (lf 918826688061136936) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 9298239969427482083368) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 141300532297766) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162407) (lf 9076599807470062682134) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 40133852274697) (lf 3277107) (lf 9076843001849941131286) (lf 40133852274697)) (node (lf 12685058227) (lf 810742501865848876) (lf 12685058227) (lf 12685058227)) (node (lf 1522263958689046594) (lf 9297996777246626889772) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139654084812974) (lf 1157540564901183538) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1252047979033116695) (lf 3440993) (lf 107764085309478) (lf 1252047979033116695)) (node (lf 67624059232307) (lf 1116992774085738550) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002144061571222) (lf 8043744285419708792884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511223) (lf 1108019656671526945) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1315079681447624741) (lf 117658683621443) (lf 8781560004074392862770) (lf 1315079681447624741)) (node (lf 1548449) (lf 1135023665269669972) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1117010363385823310) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 8560199052099731406856) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3288719399) (lf 116559171977244) (lf 8560235117180634153034) (lf 3288719399)) (node (lf 12175202411205714526218) (lf 1117002666804314140) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908841) (lf 1157536164975558678) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 8707754993589701623822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13758734481) (lf 3506497) (lf 1125990074983694372) (lf 13758734481)) (node (lf 31339772698647) (lf 1135001675037114412) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771155) (lf 8043744281021662281772) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107185) (lf 141301338636370) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14563877015) (lf 3178861) (lf 134153572876326) (lf 14563877015)) (node (lf 4094124061) (lf 1135009369000796218) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 1080963973643878454) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280234678) (lf 9224011622776840503304) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 26940786663461) (lf 107212048023568) (lf 1098987173883838534) (lf 26940786663461)) (node (lf 117111747322053) (lf 1080983770423492698) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 9150666044325327929434) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345000124) (lf 675618011981463566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130854635823246) (lf 810737553727979550) (lf 9076870068527682142312) (lf 130854635823246)) (node (lf 14027432139) (lf 8043591156435308150824) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621449416) (lf 141300398850084) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522833) (lf 9076870019049658892302) (lf 3522833) (lf 3522833)))) (node (node (node (lf 95668115996815) (lf 3244363) (lf 1071964474460454948) (lf 95668115996815)) (node (lf 135801968418967) (lf 981880387217866798) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 837765193437495342) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1157560357452955718) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072875734892573) (lf 3162487) (lf 1062964968028782630) (lf 1279072875734892573)) (node (lf 4228341807) (lf 1144024264971190339) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287955625001034) (lf 1135009369000886330) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 136905641107641) (lf 8707601867903835865096) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128104447385737) (lf 774708756306296856) (lf 1062977068562481256) (lf 128104447385737)) (node (lf 14362927298) (lf 1135043453861691459) (lf 14362927298) (lf 14362927298)) (node (lf 1826977) (lf 107761266597896) (lf 1826977) (lf 1826977)) (node (lf 140204578824383) (lf 9076536752677232869390) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11879686313) (lf 1134993975838007326) (lf 11879686313) (lf 11879686313)) (node (lf 61028331806795) (lf 7896125290236420390952) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792233005) (lf 1157560355171254308) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359007) (lf 1044917583901671446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 14026940553) (lf 3293523) (lf 9224281854147646013476) (lf 14026940553)) (node (lf 3825541145) (lf 1080962877555081268) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 9150666020136072118318) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028069) (lf 1157560358258262098) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843072142) (lf 3342715) (lf 945863685833375794) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 119852807864387) (lf 12819226783) (lf 12819226783)) (node (lf 16846119123) (lf 1080973869248528456) (lf 16846119123) (lf 16846119123)) (node (lf 140204713140443) (lf 8560090965708674318344) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1417261) (lf 1135014318682636312) (lf 8781560015069509140550) (lf 1417261)) (node (lf 128107668906181) (lf 6715425574329711493144) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 141300398669838) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 8560090969007209201678) (lf 2105585) (lf 2105585))) (node (node (lf 1089973376486105250) (lf 963877533915988008) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436465169) (lf 8855220876281263800364) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368015970476) (lf 127554154201126) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309863) (lf 945863683954327574) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 1126007669049475094) (lf 548869)) (node (lf 33538661834789) (lf 1080956277062393896) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 8855247897879028072492) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574767) (lf 130849265991713) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1736856) (lf 3473749) (lf 9076743930354720194596) (lf 1736856)) (node (lf 12416639129) (lf 837769597188259894) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 9371765743541136310324) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664461493) (lf 1108013059601661985) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 270353) (lf 3506557) (lf 1107993272419008562) (lf 270353)) (node (lf 499769) (lf 136352529055822) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 9150666034429723279432) (lf 6241869901) (lf 6241869901)) (node (lf 140204578857147) (lf 909834885995773960) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7315365933) (lf 94568939094044) (lf 8707809067571555745862) (lf 7315365933)) (node (lf 8560262142083443769540) (lf 7822239225953552613400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1089999767986520226) (lf 1071934785297694734) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3227907) (lf 891820487888912398) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187435657) (lf 3424565) (lf 9224480004834669281302) (lf 110511187435657)) (node (lf 12416622757) (lf 94568939372588) (lf 12416622757) (lf 12416622757)) (node (lf 8929206034056162730178) (lf 8043681230626878980140) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856913489) (lf 1107983372787269665) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100066162573463) (lf 3162467) (lf 1062947375842476070) (lf 100066162573463)) (node (lf 12685107379) (lf 900822190994817082) (lf 12685107379) (lf 12685107379)) (node (lf 5973401685) (lf 7822257256844736544822) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086666477617206) (lf 6051171642093026263048) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 810742502202319010) (lf 107212047613968) (lf 8707908135768241799218) (lf 810742502202319010)) (node (lf 1450145) (lf 981902377450422358) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 1135039055815114830) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 8781596009781667708936) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7449468967) (lf 119859854393372) (lf 9224317903835385970762) (lf 7449468967)) (node (lf 128656552321218) (lf 1135039055815114780) (lf 128656552321218) (lf 128656552321218)) (node (lf 1621361844068098120) (lf 1157560354231730198) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260681) (lf 8707773007988211138574) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13691617424) (lf 3227975) (lf 8560090981101837107236) (lf 13691617424)) (node (lf 65424633258023) (lf 810743601377476654) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 9150666019036560490540) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856689) (lf 141303620337780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877001) (lf 3309935) (lf 1044943972181000230) (lf 14563877001)) (node (lf 4094009373) (lf 963880282359513160) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 9298140897932261146678) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077785) (lf 7305586267904576503816) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31338833174537) (lf 1080953530431176720) (lf 1062960575888064586) (lf 31338833174537)) (node (lf 1026932878649893058) (lf 1144034163059310682) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587295) (lf 9372063014101892137072) (lf 17114587295) (lf 17114587295)) (node (lf 69827243663455) (lf 8781325797102559870990) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 7583703087) (lf 918823944785068062) (lf 7583703087) (lf 7583703087)) (node (lf 14832738507) (lf 7379535391378320605224) (lf 14832738507) (lf 14832738507)) (node (lf 16040960235) (lf 1157536165915082788) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 882795696984719382) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1187857) (lf 3440973) (lf 7748524313849688014884) (lf 1187857)) (node (lf 1107986675685277846) (lf 1135002771931029550) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 65427317907539) (lf 8855337970971087274030) (lf 65427317907539) (lf 65427317907539)) (node (lf 2007157) (lf 1157540566511796298) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613844549654) (lf 3342711) (lf 1099005860212703270) (lf 10551960982613844549654)) (node (lf 8523341879) (lf 1080976068271767619) (lf 8523341879) (lf 8523341879)) (node (lf 14832853203) (lf 9371909862027747311674) (lf 14832853203) (lf 14832853203)) (node (lf 9445854496202495295672) (lf 107761266638856) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1044931881915941000) (lf 837759151089598488) (lf 1071986466840494188) (lf 1044931881915941000)) (node (lf 12101460473106039095304) (lf 1144052852273938499) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777873) (lf 1044909887320236040) (lf 1777873) (lf 1777873)) (node (lf 9445881521099733975230) (lf 945833992576614414) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 16174686353) (lf 878297596123529256) (lf 16174686353) (lf 16174686353)) (node (lf 61029271330891) (lf 8043735271623384268840) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091627) (lf 13153648673) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522847) (lf 882803393566228502) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 2483101701) (lf 3326251) (lf 9076689879462610255894) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 1134999473396146216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 7527091331768779194412) (lf 16174948553) (lf 16174948553)) (node (lf 1648386740367253550) (lf 141303753916454) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1237015) (lf 3359067) (lf 9003056033251550101540) (lf 1237015)) (node (lf 16711622837) (lf 107214598160438) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 9371783757939645825076) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513076) (lf 1157559260491448428) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 3408255) (lf 8560181060790966075442) (lf 1351843)) (node (lf 96718788214909369626001440) (lf 139648916504654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 9372062992111659581512) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034555501134010) (lf 1071964472581406728) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15906250925) (lf 100066497314844) (lf 8781695123058330501190) (lf 15906250925)) (node (lf 8560262142083443769480) (lf 7896044216647034552344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 1157562552718147598) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 1062957273729302542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 109961364504713) (lf 3440955) (lf 909817289648685092) (lf 109961364504713)) (node (lf 134702859460773) (lf 981879287706239020) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8043699245025388494892) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 108864805806150) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 3309923) (lf 1125997771565187110) (lf 1253401)) (node (lf 138001528610995) (lf 963872585778118714) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 9297996782744185028662) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672183) (lf 7305550239107557474312) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682631049378) (lf 783715955024183312) (lf 9076897060438632464434) (lf 1026919682631049378)) (node (lf 581699) (lf 1117010366271782998) (lf 581699) (lf 581699)) (node (lf 6376087583) (lf 8855419057754612645974) (lf 6376087583) (lf 6376087583)) (node (lf 139105067245805) (lf 9003056017858387312648) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 91277957943850287122137102) (lf 138551552344092) (lf 9076843030437243453514) (lf 91277957943850287122137102)) (node (lf 59928820162635) (lf 7895981175048344272936) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803301) (lf 141298250334244) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293455) (lf 8781596013080202592270) (lf 3293455) (lf 3293455)))) (node (node (node (lf 43433863553039) (lf 3375433) (lf 9076599815166644076580) (lf 43433863553039)) (node (lf 65424633159703) (lf 900815593925050414) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368581) (lf 9372080991117006307372) (lf 14564368581) (lf 14564368581)) (node (lf 9445818463007429755056) (lf 1157536168196784198) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698373279) (lf 3441009) (lf 1107994367903711270) (lf 14698373279)) (node (lf 12685107373) (lf 1080973869248479299) (lf 12685107373) (lf 12685107373)) (node (lf 9150562459341049888920) (lf 8043681238323460374586) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113643749955257345633878072) (lf 738665108229881864) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727112224777) (lf 1134986279256612880) (lf 1126010970671366218) (lf 57727112224777)) (node (lf 47834058006599) (lf 1135039058432458864) (lf 47834058006599) (lf 47834058006599)) (node (lf 761889) (lf 141300800765985) (lf 761889) (lf 761889)) (node (lf 115457138711704186634616894) (lf 882795696447848462) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288670225) (lf 963859941058854942) (lf 3288670225) (lf 3288670225)) (node (lf 15906513101) (lf 7527172394363048755240) (lf 15906513101) (lf 15906513101)) (node (lf 16040943819) (lf 1044925284308811812) (lf 16040943819) (lf 16040943819)) (node (lf 3522841) (lf 8707601875600417259542) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9731956873) (lf 3408207) (lf 9076689887159191650340) (lf 9731956873)) (node (lf 3825655861) (lf 837768497676632116) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 1135002771931119662) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329169461) (lf 1157559258209747018) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095703) (lf 3473785) (lf 1099009158747635750) (lf 12819095703)) (node (lf 12819325111) (lf 1135019264605519939) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9150666026733141884986) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727731871803) (lf 1062924286098194440) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3959808045) (lf 107212584894488) (lf 1099009164116394094) (lf 3959808045)) (node (lf 128106595147973) (lf 9298239956233342550032) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445732885817342951584) (lf 738668412871671822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 1056895) (lf 1098956382188912654) (lf 1056895) (lf 1056895))) (node (node (lf 168228903354419) (lf 900812295390167080) (lf 168228903354419) (lf 168228903354419)) (node (lf 100949364644900102929465414) (lf 9298140890235679752232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 108856349081633) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260709) (lf 8560090973405255712790) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 40133852209157) (lf 3162419) (lf 9076743922658138800150) (lf 40133852209157)) (node (lf 12416622771) (lf 783720904101576748) (lf 12416622771) (lf 12416622771)) (node (lf 1728595) (lf 7379535393577343860780) (lf 1728595) (lf 1728595)) (node (lf 139654084813034) (lf 141300398964786) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 47832447049751) (lf 3318163) (lf 9076870031144286797860) (lf 47832447049751)) (node (lf 9150418326558640242840) (lf 981884785264377910) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116066455) (lf 7896125296833490157620) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040562678857908) (lf 1108016358136594465) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 24741763391493) (lf 3539327) (lf 7748542335944778924082) (lf 24741763391493)) (node (lf 2105535) (lf 1080980466318344259) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 8855419052257054507084) (lf 8389369885) (lf 8389369885)) (node (lf 9372076526007534436538) (lf 8560181037701221892104) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 15906349229) (lf 112161125400604) (lf 9076870049835984470086) (lf 15906349229)) (node (lf 43435877294091) (lf 8043681219631762702360) (lf 43435877294091) (lf 43435877294091)) (node (lf 16443547845) (lf 1157522970835828758) (lf 16443547845) (lf 16443547845)) (node (lf 3375365) (lf 7453376396575170412558) (lf 3375365) (lf 3375365)))) (node (node (node (lf 122891) (lf 3408193) (lf 1071946878649942052) (lf 122891)) (node (lf 1499191) (lf 1080958476085649452) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 7896161321232462676012) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 111225898279994892218925104) (lf 115461874925601) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330573028833030774792) (lf 3228009) (lf 127556503011366) (lf 10330573028833030774792)) (node (lf 1548349) (lf 1080966172667043898) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 9371846809433940754486) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371822262) (lf 8707502788712033533960) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 161631833489447) (lf 900809545336029200) (lf 1044943978355294278) (lf 161631833489447)) (node (lf 1630403) (lf 1144031966183538774) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 9298239994716249522262) (lf 8523604047) (lf 8523604047)) (node (lf 139104664527069) (lf 9224443968341068857352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 130854635831471) (lf 756694358199435294) (lf 9224480033421971603530) (lf 130854635831471)) (node (lf 1495254456089575501) (lf 9371729708147047514152) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 136905372803241) (lf 107763145670689) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440913) (lf 9076842997451894620174) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9961593105863934074890) (lf 3539273) (lf 945863684893851684) (lf 9961593105863934074890)) (node (lf 135802102669463) (lf 954858789453594670) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482325) (lf 7896026214343152943150) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 1157554859894734918) (lf 16443662515) (lf 16443662515))) (node (node (lf 1786042) (lf 3539313) (lf 1062960569982205990) (lf 1786042)) (node (lf 16980091053) (lf 1135017065582231619) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195859) (lf 9298077849736501100602) (lf 67626341195859) (lf 67626341195859)) (node (lf 136905775456441) (lf 7453223270889304653832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289445) (lf 107212584484888) (lf 1098993770953605202) (lf 128104984289445)) (node (lf 1468220762757849154) (lf 1144046255204073539) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827033) (lf 74769341095944) (lf 1827033) (lf 1827033)) (node (lf 140204578889951) (lf 8560027918612425900046) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11879702697) (lf 1116982328389730334) (lf 11879702697) (lf 11879702697)) (node (lf 15906611405) (lf 9371846801737359360040) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930637) (lf 1071946882073083940) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473693) (lf 891795194289373206) (lf 3473693) (lf 3473693)))) (node (node (node (lf 114908697059465) (lf 3195219) (lf 8707773020082839044132) (lf 114908697059465)) (node (lf 3825639465) (lf 954862087988478004) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 9371909855430677545006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 1157552661676752978) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14966841503) (lf 3219847) (lf 1126035154961088550) (lf 14966841503)) (node (lf 12819292335) (lf 117658683621454) (lf 12819292335) (lf 12819292335)) (node (lf 16846151899) (lf 8855355999663247949896) (lf 16846151899) (lf 16846151899)) (node (lf 1702429936633724986) (lf 7305712368694143107080) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 163830319906826) (lf 1080953530968047640) (lf 7748542346939895201862) (lf 163830319906826)) (node (lf 128106595147913) (lf 6715389545532692463640) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876163) (lf 107761669251086) (lf 1876163) (lf 1876163)) (node (lf 2105599) (lf 7305712371992677990414) (lf 2105599) (lf 2105599))) (node (node (lf 837769598330101922) (lf 92369916117032) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 5436465229) (lf 9372026945722454507560) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 141300800765990) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211559) (lf 9224173760060007530518) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 40134926016521) (lf 3309875) (lf 9003083047152732979222) (lf 40134926016521)) (node (lf 134702859460787) (lf 819749701120606252) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157712302146) (lf 9371783753541599313964) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139654017663150) (lf 1157552659529269298) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 100615985504407) (lf 3473761) (lf 891810587452260390) (lf 100615985504407)) (node (lf 4228341811) (lf 1135007172595253302) (lf 4228341811) (lf 4228341811)) (node (lf 9076770979996205891734) (lf 9371909858729212428340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440148023) (lf 1157560360539963508) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1315075283132653572) (lf 138549404860483) (lf 9076707909254282559538) (lf 1315075283132653572)) (node (lf 2105533) (lf 1135023662652096579) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 1144031961552699470) (lf 14832804045) (lf 14832804045)) (node (lf 68727732084797) (lf 8707773004689676255240) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3288719375) (lf 116561319460892) (lf 8707809069770579001418) (lf 3288719375)) (node (lf 12175256454401242972170) (lf 1080976068271767580) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642313) (lf 1044917583901630486) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 8781541969884674048014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409168) (lf 3522881) (lf 882803394505752612) (lf 1409168)) (node (lf 65424767508519) (lf 1135001672419401772) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368595) (lf 9150548925446248644652) (lf 14564368595) (lf 14564368595)) (node (lf 132507192074449) (lf 141302815031400) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462601) (lf 3244397) (lf 135253084520486) (lf 101715094462601)) (node (lf 8389107771) (lf 1144016570873266234) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 1116992771199713334) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 6051207670890045292552) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174565) (lf 963859940119330832) (lf 1107994373138595910) (lf 31338833174565)) (node (lf 125907840344261) (lf 1117012565295038554) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 9298239996915272777818) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513899808129212) (lf 6567716508253387145230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1450033) (lf 819744752982736926) (lf 9076897093423981297774) (lf 1450033)) (node (lf 121509793849541) (lf 9371756729744811786280) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621449384) (lf 891802890870751265) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3211543) (lf 9224443971639603740686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10604380303) (lf 3260747) (lf 1098986072224727076) (lf 10604380303)) (node (lf 135802505322647) (lf 1080959579020197934) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 8855274920576303972398) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 1126008766681628705) (lf 16846315731) (lf 16846315731))) (node (node (lf 1279072875734892573) (lf 3211639) (lf 1071972167417741350) (lf 1279072875734892573)) (node (lf 4228341791) (lf 112161125417036) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 1144016568389845050) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445854497302812360920) (lf 8781388844198808289288) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104984289417) (lf 878296495538143256) (lf 1071984267817238632) (lf 128104984289417)) (node (lf 1646665) (lf 1135043458626453624) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 107762945163272) (lf 1810649) (lf 1810649)) (node (lf 140204578693311) (lf 801718802353274894) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11879686289) (lf 1144003926154002462) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139599) (lf 8043699242826365239336) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639378441600868428) (lf 1125990077601628196) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3408159) (lf 1062931982679588886) (lf 3408159) (lf 3408159)))) (node (node (node (lf 14027202705) (lf 3342675) (lf 8560235096289913225252) (lf 14027202705)) (node (lf 8120639529) (lf 1116991674574110772) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 9298239972726016966702) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028053) (lf 1157562557281550418) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1318945) (lf 3375485) (lf 1044942877635706930) (lf 1318945)) (node (lf 17114325167) (lf 131952334995534) (lf 17114325167) (lf 17114325167)) (node (lf 16846119115) (lf 1144024264971239496) (lf 16846119115) (lf 16846119115)) (node (lf 140204713140411) (lf 8707664918298619166728) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3288703013) (lf 1144003925751349272) (lf 9002920943954426413126) (lf 3288703013)) (node (lf 119310502109321) (lf 6862999526919656341528) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925283) (lf 1157533965415399438) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8707664921597154050062) (lf 3162371) (lf 3162371))) (node (node (lf 1089973376620322978) (lf 981877088682983464) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 9297942734051098345516) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 127552006717478) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3326247) (lf 1044942875756658710) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548875) (lf 3244331) (lf 7453376400973216923670) (lf 548875)) (node (lf 64325524299827) (lf 1116985077504344104) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432137) (lf 9297969755648862617644) (lf 14027432137) (lf 14027432137)) (node (lf 62129856700463) (lf 130850541649958) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14228553880) (lf 3359063) (lf 9224317882944665042980) (lf 14228553880)) (node (lf 16711622839) (lf 900819991971561526) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 7379535397975390371892) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664330421) (lf 1157560359734657128) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319071) (lf 3539325) (lf 1126007670928523314) (lf 1319071)) (node (lf 499745) (lf 138549404860494) (lf 499745) (lf 499745)) (node (lf 8389369947) (lf 9298239987019668127816) (lf 8389369947) (lf 8389369947)) (node (lf 140204578660539) (lf 945863683014803464) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11068532865974057410596) (lf 107213926793244) (lf 8781596043866528170054) (lf 11068532865974057410596)) (node (lf 7969930299079227113608) (lf 7896026202248525037592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 1157555955648282638) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 909834886398427150) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261177481) (lf 3359031) (lf 801730896981180452) (lf 110512261177481)) (node (lf 134702591025317) (lf 94563235029036) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639938) (lf 9150485875051465343020) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 62129856913457) (lf 1157560356110778418) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117658348617879) (lf 3195235) (lf 1071954575231434790) (lf 117658348617879)) (node (lf 138001394393267) (lf 918836589504331834) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401673) (lf 7896044233139708969014) (lf 5973401673) (lf 5973401673)) (node (lf 1684412239320891446) (lf 639585916427550728) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8412526040113757855906) (lf 734173610343907344) (lf 8781695112063214223410) (lf 8412526040113757855906)) (node (lf 2105521) (lf 981902379597906006) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 1144050653250650190) (lf 6376087639) (lf 6376087639)) (node (lf 114852675792889672658288700) (lf 9002956938666584981512) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7449600047) (lf 131952334995484) (lf 8707908148962381332554) (lf 7449600047)) (node (lf 1053962173263995074) (lf 1144050653250650140) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1621361844068098088) (lf 90162503909409) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326217) (lf 8781559984283183562766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171471) (lf 3260743) (lf 8707664933691781955620) (lf 1171471)) (node (lf 65424633258007) (lf 819750800632234030) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916741) (lf 9372026947921477763116) (lf 14295916741) (lf 14295916741)) (node (lf 9445818464107210014928) (lf 135253084520481) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14564139161) (lf 3342703) (lf 1062958370958917670) (lf 14564139161)) (node (lf 8389107757) (lf 963880284506996808) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 9371927874227233570870) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 8559964864919107715080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999399) (lf 1116982327450206224) (lf 1071967775142821962) (lf 57728185999399)) (node (lf 1026937276696404162) (lf 1144034160575987779) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1144036915530088606) (lf 9372081028500401651824) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 69826975227967) (lf 9076473702282449567758) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288703017) (lf 89620801503262) (lf 3288703017) (lf 3288703017)) (node (lf 15906480331) (lf 8043618178033072422952) (lf 15906480331) (lf 15906480331)) (node (lf 16846266603) (lf 945846087204503585) (lf 16846266603) (lf 16846266603)) (node (lf 3408153) (lf 7305649325995941199894) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10035389090458612408334) (lf 3457357) (lf 8560181053094384680996) (lf 10035389090458612408334)) (node (lf 1107989974287310998) (lf 1144009973803499566) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003847) (lf 9371846805035894243374) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867093) (lf 1157552661139882058) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613844549646) (lf 3408249) (lf 1108013059601661990) (lf 10551960982613844549646)) (node (lf 4228243487) (lf 1117004868713644108) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139083) (lf 8855419042361449857082) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 891787497707978760) (lf 2056315) (lf 2056315))) (node (node (lf 1044936279962452104) (lf 878304192119652376) (lf 1099008064604766316) (lf 1044936279962452104)) (node (lf 99135754527527676485877768) (lf 1144052856904466556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105561) (lf 1157552656710696968) (lf 2105561) (lf 2105561)) (node (lf 9445881521099197104318) (lf 1044913185855160334) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466419) (lf 810740302842593320) (lf 1466419) (lf 1466419)) (node (lf 52232104534031) (lf 9371900844932887904296) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127639757) (lf 13154656294) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178789) (lf 7305712376390724501526) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 142938927595525) (lf 3506477) (lf 7748542320551616135190) (lf 142938927595525)) (node (lf 11363716799950966136882) (lf 1135014319756378152) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 7822239236948668891180) (lf 14027399313) (lf 14027399313)) (node (lf 1648379043718479918) (lf 141304022384678) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 30238650343447) (lf 3391835) (lf 9076843009546522525732) (lf 30238650343447)) (node (lf 12416524441) (lf 954863187500105782) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 7527172400960118521908) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618382004) (lf 1157560360003092588) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1466531) (lf 3441023) (lf 8707755013380910923826) (lf 1466531)) (node (lf 1564861) (lf 139646433083459) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701)) (node (lf 9372081034555501002938) (lf 1107993269600436232) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12684992677) (lf 102265520603164) (lf 9076843028238220197958) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 9371783742546483036184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 82465922490390) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1071964472984059918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109962438246537) (lf 3522875) (lf 945846087204519972) (lf 109962438246537)) (node (lf 16443220149) (lf 981879282807103532) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610195) (lf 8855355984270085161004) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225898279995991999184976) (lf 141300533329990) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10330573015638421454856) (lf 3342691) (lf 108864805060646) (lf 10330573015638421454856)) (node (lf 16845889723) (lf 963877535123947578) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 7822320307239519846454) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 7453124191697502322696) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 810737552788455440) (lf 9224480020227832070194) (lf 30239724216359)) (node (lf 614467) (lf 1135024764781297750) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 9298140915524447191126) (lf 6376054863) (lf 6376054863)) (node (lf 139105067245789) (lf 9076842994153359736840) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 131403519221903) (lf 139648916504604) (lf 9224416983027188301898) (lf 131403519221903)) (node (lf 59929625469003) (lf 9371720700947792756776) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789388489) (lf 801730896981164065) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326223) (lf 9076743918260092289038) (lf 3326223) (lf 3326223)))) (node (node (node (lf 43432789794827) (lf 3408201) (lf 9224173767756588924964) (lf 43432789794827)) (node (lf 93696104730989123407757334) (lf 918829992434565166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449557) (lf 7822230230848925761582) (lf 16443449557) (lf 16443449557)) (node (lf 16577896691) (lf 1157540566243360838) (lf 16577896691) (lf 16577896691))) (node (node (lf 1523870) (lf 3457393) (lf 1126008766681628710) (lf 1523870)) (node (lf 16980091067) (lf 1117002669690388552) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 7896125300132025040954) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 6567779555349635563528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999369) (lf 1135014318145765392) (lf 1044950575425060946) (lf 57728185999369)) (node (lf 12027664488512367419458) (lf 1135039055815114819) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 663585) (lf 141303216980001) (lf 663585) (lf 663585)) (node (lf 115457138711704186097745982) (lf 7305649321597894688782) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7583703081) (lf 963877533244899358) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 7822320299542938452008) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250187) (lf 1157552658589745188) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 8781388851895389683734) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11879456911) (lf 3440975) (lf 9224263839749136498724) (lf 11879456911)) (node (lf 3825655849) (lf 900818892459933748) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 1144009971320078382) (lf 65427317907479) (lf 65427317907479)) (node (lf 1675407239156768852) (lf 1157560357721391178) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14966579351) (lf 3506553) (lf 1108016358136594470) (lf 14966579351)) (node (lf 12819325103) (lf 1144026466477916236) (lf 12819325103) (lf 12819325103)) (node (lf 14967070931) (lf 9298239979323086733370) (lf 14967070931) (lf 14967070931)) (node (lf 69827243499579) (lf 1071931485487153160) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3154485259) (lf 963859940656201752) (lf 1108016363371151470) (lf 3154485259)) (node (lf 110514274869385) (lf 6715371531134182948888) (lf 110514274869385) (lf 110514274869385)) (node (lf 2900034) (lf 78067875979278) (lf 2900034) (lf 2900034)) (node (lf 1056893) (lf 1107963581577871374) (lf 1056893) (lf 1056893))) (node (node (lf 168229171789875) (lf 900812289283219496) (lf 168229171789875) (lf 168229171789875)) (node (lf 100949364644900102929465358) (lf 9371927866530652176424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 108862456250406) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309861) (lf 8707664925995200561174) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 40134925950981) (lf 3195187) (lf 9224317875248083648534) (lf 40134925950981)) (node (lf 134702591025331) (lf 783720897659125804) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618231379) (lf 7527109346167288709164) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262788374702) (lf 1157533967831318578) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1252030385236410391) (lf 3375457) (lf 9076897052742051069988) (lf 1252030385236410391)) (node (lf 1531963) (lf 1080963977066709046) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9371864822732938641460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 1157560360137310318) (lf 2023543) (lf 2023543))) (node (node (lf 29139809902597) (lf 95668450910254) (lf 8560199075189475590194) (lf 29139809902597)) (node (lf 1548473) (lf 1117009266760155220) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 9150666036628746534988) (lf 14832853205) (lf 14832853205)) (node (lf 2072701) (lf 8781541966586139164680) (lf 2072701) (lf 2072701))) (node (node (lf 1062952877965025444) (lf 10939383836) (lf 9224444002425929318470) (lf 1062952877965025444)) (node (lf 50033081278475) (lf 9372026936926361485336) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443547813) (lf 141300398735382) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 7748524301755060109326) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033287691) (lf 3440961) (lf 1098968476816818212) (lf 5033287691)) (node (lf 31339772796967) (lf 1116987276527599660) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531287651155116117) (lf 8043735273822407524396) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 132507192107241) (lf 115461875572818) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893321) (lf 3309929) (lf 129755526299686) (lf 10268893321)) (node (lf 4094124085) (lf 1116994973108994106) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 9371864823832450269238) (lf 8120901657) (lf 8120901657)) (node (lf 1117028513516011702) (lf 8781289765007005958152) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 161631833538599) (lf 918823943845543952) (lf 1062958376864809030) (lf 161631833538599)) (node (lf 1663171) (lf 1080983768276009050) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 9372026971011221946454) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345131228) (lf 9076897037348888281096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 130853696299150) (lf 774708756708950046) (lf 8781695129655400267858) (lf 130853696299150)) (node (lf 114912724082885) (lf 7379508369780556333096) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 107763146694692) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457297) (lf 8781713106670514438158) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9961593105864873598986) (lf 3162443) (lf 1044942876696182820) (lf 9961593105864873598986)) (node (lf 105015642841239) (lf 963865988708352046) (lf 105015642841239) (lf 105015642841239)) (node (lf 16443416773) (lf 8855256906177794457646) (lf 16443416773) (lf 16443416773)) (node (lf 16846348531) (lf 1157555959406379078) (lf 16846348531) (lf 16846348531))) (node (node (lf 14631256222) (lf 3178869) (lf 1071967769371164710) (lf 14631256222)) (node (lf 1564735) (lf 1135017070347386952) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 981886979388588090) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775325369) (lf 7748371176069194350600) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101716168319113) (lf 734173610880778264) (lf 1108000970208362578) (lf 101716168319113)) (node (lf 117661167575234) (lf 1144046259834699888) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 88519813152776) (lf 1827025) (lf 1827025)) (node (lf 140204578889919) (lf 8707601871202370748430) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11879702673) (lf 1116979577060089886) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 918826688195428392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 1157555957124677668) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490077) (lf 909809593067290646) (lf 3490077) (lf 3490077)))) (node (node (node (lf 114910844559503) (lf 3227987) (lf 8781559996377811468324) (lf 114910844559503)) (node (lf 3825639449) (lf 963869287243235380) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 8855419035764380090414) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 1157554860700041298) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105014031999119) (lf 3244411) (lf 891820490304831538) (lf 105014031999119)) (node (lf 12819292319) (lf 117660831105102) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 9150503904843137646664) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204713140467) (lf 7453286321284087955464) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 163831125213194) (lf 1116982327987077144) (lf 8560199086184591867974) (lf 163831125213194)) (node (lf 128107132035269) (lf 7822194189957278826520) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876131) (lf 107762945212430) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 7453286324582622838798) (lf 2105597) (lf 2105597))) (node (node (lf 8929061901273753084066) (lf 92364211773480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465225) (lf 9372062974519473537064) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 141301337702438) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227943) (lf 891820488425783318) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 40134926082057) (lf 3326259) (lf 9076870023447705403414) (lf 40134926082057)) (node (lf 12148170917) (lf 837764099630121004) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846519874) (lf 7527172396562072010796) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1974385) (lf 1157554858552557618) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 3490145) (lf 909824986230177830) (lf 118208171548823)) (node (lf 8254906427) (lf 1135007169977540662) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002144061472918) (lf 9371927873127721943092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 1157562559563251828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1315079681179164676) (lf 139648916504643) (lf 8560235103986494619698) (lf 1315079681179164676)) (node (lf 1515697) (lf 1135023667417153620) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 1135026961187029070) (lf 16980353237) (lf 16980353237)) (node (lf 68727732019293) (lf 8781559980984648679432) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7449485359) (lf 117658683621404) (lf 8781596046065551425610) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 1080981565829988380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 1157554856673509398) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 9076689875064563744782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1671312) (lf 3547567) (lf 7305712384087305895972) (lf 1671312)) (node (lf 34638307680295) (lf 1135014320024813612) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 9371909854331165917228) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 141303083466860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307280507017) (lf 3211631) (lf 137452107808806) (lf 119307280507017)) (node (lf 4094074925) (lf 1144016568389754938) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 9371900852629469298742) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393833) (lf 675614713446580232) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 22542605918217) (lf 963877532305375248) (lf 1126008771648110662) (lf 22542605918217)) (node (lf 125908377215173) (lf 1117012562409111619) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 9298276025712291807322) (lf 14967070879) (lf 14967070879)) (node (lf 9445872510601273245884) (lf 882787999866339342) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3288719405) (lf 837759151492251678) (lf 9224480056511715786868) (lf 3288719405)) (node (lf 130305886871749) (lf 6863008542915004121128) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992018976014504) (lf 891802896977936420) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277079) (lf 9224480000436622770190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11678122127) (lf 3293515) (lf 1107993271479484452) (lf 11678122127)) (node (lf 855785096552530070) (lf 1080959575597277230) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65426915254355) (lf 9297996778346138517550) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315699) (lf 1157562556476244038) (lf 16846315699) (lf 16846315699))) (node (node (lf 1279072875734892573) (lf 3252619) (lf 1108000964973576230) (lf 1279072875734892573)) (node (lf 8523341883) (lf 963882481382768716) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844770185290) (lf 9371900854828492554298) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445854497302812360888) (lf 9002749773083725561864) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128105521160329) (lf 783715955561054232) (lf 1099005865581510760) (lf 128105521160329)) (node (lf 57729796874311) (lf 1144050655733727352) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810641) (lf 107761267384328) (lf 1810641) (lf 1810641)) (node (lf 140204310388959) (lf 107761669292046) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 16174686381) (lf 774711505823563816) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534087) (lf 9371864816135868874792) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441600868396) (lf 1157562554194542628) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3440927) (lf 1071939182068547606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7674638256168252850312) (lf 3375445) (lf 8707809048879858073636) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 1135006073083625524) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 9372062977818008420398) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 1157554862176436328) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270367) (lf 3391869) (lf 1062957276145221682) (lf 270367)) (node (lf 17114325151) (lf 131948912164931) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 9371909869724328706120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067229403) (lf 8781451894593591590920) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 7315267629) (lf 89620801110044) (lf 9076707920249398837318) (lf 7315267629)) (node (lf 128106595131529) (lf 7379508360984463310872) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 1157536164438687758) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8781451897892126474254) (lf 3187075) (lf 3187075))) (node (node (lf 1482805) (lf 981877083783847976) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 7379508371979579588652) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 141302814277670) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3424553) (lf 1062957274266173462) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 141841429250052) (lf 3260715) (lf 7748524306153106620438) (lf 141841429250052)) (node (lf 64324987412517) (lf 1116985074618228776) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 9371756731943835041836) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 141303216980006) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1736884) (lf 3424599) (lf 8707908128071660404772) (lf 1736884)) (node (lf 12416622761) (lf 918834390481076278) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 7896044232040197341236) (lf 135804116164807) (lf 135804116164807)) (node (lf 134705544077493) (lf 1157562558757945448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1319065) (lf 3359103) (lf 7453376416366379712562) (lf 1319065)) (node (lf 1056825) (lf 138546787237955) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 9372026963314640552008) (lf 6241869853) (lf 6241869853)) (node (lf 138004481663163) (lf 1044942874817134600) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 11879686309) (lf 95668450738204) (lf 9002956972751445442630) (lf 11879686309)) (node (lf 8560226109437932765320) (lf 8043600154838469885976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 1157559254183215118) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 945863683417456654) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 107763145687076) (lf 110512261243017)) (node (lf 16443187381) (lf 963864889196724268) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970819895490) (lf 7822338316140471222316) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 62129722695761) (lf 1157562555134066738) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117659959230615) (lf 3228003) (lf 1098976173398310950) (lf 117659959230615)) (node (lf 16845873339) (lf 918836583665786938) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 8043618185729653817398) (lf 8120901719) (lf 8120901719)) (node (lf 1684415537855774774) (lf 6567680476157833232392) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1026915284316102818) (lf 756694357259911184) (lf 9076843017243103920178) (lf 1026915284316102818)) (node (lf 9445588753034933305504) (lf 1080981569252753494) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 9298239993616737894484) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792889672121417788) (lf 9076743914961557405704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7449468943) (lf 136350381572124) (lf 8781695125257353756746) (lf 7449468943)) (node (lf 128657491845314) (lf 1144052852273938460) (lf 128657491845314) (lf 128657491845314)) (node (lf 1621357445551554600) (lf 90170758316068) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211535) (lf 9076707889463073259534) (lf 3211535) (lf 3211535)))) (node (node (node (lf 25840603766799) (lf 3293511) (lf 8781451909986754379812) (lf 25840603766799)) (node (lf 34638307581975) (lf 837765199141748782) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416787) (lf 9298276000423524368428) (lf 16443416787) (lf 16443416787)) (node (lf 9445818464107209818288) (lf 141303754555510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119309428007049) (lf 3375473) (lf 1071965570347876390) (lf 119309428007049)) (node (lf 8389107741) (lf 981894680869027912) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 9298239977124063477814) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 8781325793804024987656) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727112241161) (lf 1116971880478695440) (lf 1098989372907094090) (lf 57727112241161)) (node (lf 1026937276964839618) (lf 1117024659922944112) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 778333) (lf 9372081032898448162936) (lf 778333) (lf 778333)) (node (lf 115457138711704186634747998) (lf 738668406764765198) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3288702993) (lf 107212987547678) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 9297996775047603634216) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1157540563961659428) (lf 15906726091) (lf 15906726091)) (node (lf 3424537) (lf 7748371183765775745046) (lf 3424537) (lf 3424537)))) (node (node (node (lf 82209907429036952849072136) (lf 3490125) (lf 8781541981979301953572) (lf 82209907429036952849072136)) (node (lf 1107989974220161174) (lf 1144009971319988270) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 47834326425623) (lf 1080959575597367342) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867061) (lf 1157554860163170378) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550765582) (lf 3424633) (lf 1071986461069115430) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 1117004865827602499) (lf 8523341871) (lf 8523341871)) (node (lf 16846135515) (lf 9150566947541339553850) (lf 16846135515) (lf 16846135515)) (node (lf 69827377979483) (lf 945830694041731080) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1044936280432255112) (lf 900809545872900120) (lf 1108015263859523692) (lf 1044936280432255112)) (node (lf 114912455614661) (lf 6198817656675055681552) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 1157555955245629448) (lf 2105553) (lf 2105553)) (node (lf 9445881518900173848766) (lf 1062927584633077774) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 32439284441139) (lf 819747502097350696) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 8043744278822639026216) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091621) (lf 13154394150) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195173) (lf 7453286328980669349910) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1122313) (lf 3359023) (lf 8560199059796312801302) (lf 1122313)) (node (lf 11363716799950966136868) (lf 1144006675268616232) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 8043600165833586163756) (lf 16174948497) (lf 16174948497)) (node (lf 1648386740299874350) (lf 107764085309473) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47830836387863) (lf 3490139) (lf 8781713118765142343716) (lf 47830836387863)) (node (lf 16711622825) (lf 963870386754863158) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 7896107282434980642868) (lf 122609976533143) (lf 122609976533143)) (node (lf 9150688575524852891828) (lf 1157562559026380908) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351717) (lf 3473791) (lf 8781541989675883348018) (lf 1351717)) (node (lf 1564857) (lf 139651063988302) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 1080976068271784012) (lf 8389369933) (lf 8389369933)) (node (lf 9372081034554964132026) (lf 1126007668109950984) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 130304812884133) (lf 109962102112284) (lf 8781713137456840015942) (lf 130304812884133)) (node (lf 1663051) (lf 7822320290746845429784) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 82472029437974) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 1107993270003089422) (lf 3326211) (lf 3326211)))) (node (node (node (lf 109962438312073) (lf 3350935) (lf 1044925280483065892) (lf 109962438312073)) (node (lf 16443154597) (lf 981891932693938220) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 9150503889449974857772) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 111225898279995991998988336) (lf 111063829061706) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10330573028833030774806) (lf 3178857) (lf 111063828348966) (lf 10330573028833030774806)) (node (lf 16845856947) (lf 981886984287633466) (lf 16845856947) (lf 16845856947)) (node (lf 5973385241) (lf 7896107283534492270646) (lf 5973385241) (lf 5973385241)) (node (lf 140204310192311) (lf 7748272096877392019464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1324087980348211239) (lf 819744752043212816) (lf 909835989533933638) (lf 1324087980348211239)) (node (lf 680003) (lf 1135024766928781398) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 9371927891819419615318) (lf 8523604055) (lf 8523604055)) (node (lf 139105067245757) (lf 9224416946743304585224) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 131404458745999) (lf 139646432993308) (lf 8781713139655863271498) (lf 131404458745999)) (node (lf 1495245659191222346) (lf 6715398561528040243240) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 132506789388457) (lf 801730904430362660) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375377) (lf 8707908115977032499214) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43433863667727) (lf 3424585) (lf 891820489365307428) (lf 43433863667727)) (node (lf 101717107957911) (lf 95668451000366) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 9150395804158429397038) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846332147) (lf 1044943972181000225) (lf 16846332147) (lf 16846332147))) (node (node (lf 1786014) (lf 3482023) (lf 945866977925742630) (lf 1786014)) (node (lf 12685058221) (lf 1117002666804314179) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278219) (lf 8855355991966666555450) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 882795696045195272) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 89464347826477860678582280) (lf 1144003925214478352) (lf 1062964973934575698) (lf 89464347826477860678582280)) (node (lf 1468216364308684866) (lf 1135039060579942512) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 106390194915959185433296928) (lf 141303753916449) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 115457138711701987074490430) (lf 7453223274187839537166) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7583703057) (lf 981874339568369694) (lf 7583703057) (lf 7583703057)) (node (lf 14832738501) (lf 7896107275837910876200) (lf 14832738501) (lf 14832738501)) (node (lf 1126030764565946570) (lf 1157554857613033508) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3391773) (lf 9076536757075279380502) (lf 3391773) (lf 3391773)))) (node (node (node (lf 14026940559) (lf 3457359) (lf 7748542328248197529636) (lf 14026940559)) (node (lf 3825655833) (lf 918833290969448500) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 9150539919346505515054) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675407239156768820) (lf 1157562556744679498) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 12819095695) (lf 3539321) (lf 1126030756914511910) (lf 12819095695)) (node (lf 12819325087) (lf 1144026463994478659) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 9298276008120105762874) (lf 138003676356811) (lf 138003676356811)) (node (lf 1702429936701104218) (lf 1107960283042988040) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 3959808011) (lf 963877532842246168) (lf 1126030761880666222) (lf 3959808011)) (node (lf 128107132035271) (lf 7895963151853741735960) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 78073982926862) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 1125977980355788814) (lf 1056889) (lf 1056889))) (node (node (lf 168229171806259) (lf 918826693899681832) (lf 168229171806259) (lf 168229171806259)) (node (lf 100949364644900102929432590) (lf 9150666016837537234984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 108860308766758) (lf 130307497500845) (lf 130307497500845)) (node (lf 3326245) (lf 8781451902290172985366) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 22541666230281) (lf 3227955) (lf 8781695096670051434518) (lf 22541666230281)) (node (lf 103915996995749) (lf 878297596391964716) (lf 103915996995749) (lf 103915996995749)) (node (lf 12470404365078758056002) (lf 8043618180232095678508) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 131957436268718) (lf 1157536166854606898) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1252047979033067543) (lf 3408225) (lf 9224480012531250675748) (lf 1252047979033067543)) (node (lf 4094124083) (lf 1080963973643788342) (lf 4094124083) (lf 4094124083)) (node (lf 8191327264458147414166) (lf 9371900851529957670964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511255) (lf 1157562559160598638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078338053) (lf 100066497421366) (lf 8707773027779420438578) (lf 29140078338053)) (node (lf 1548465) (lf 1117009263874179139) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 9298276018015710412876) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084845) (lf 7748542312855034740744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1433647) (lf 13086867484) (lf 9224480031222948347974) (lf 1433647)) (node (lf 12175256455500821782594) (lf 9372080980121890029592) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15369543845) (lf 891801246972297238) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 8560181040999756775438) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614411) (lf 3473729) (lf 1107975676205776932) (lf 614411)) (node (lf 65424767508531) (lf 1116987273641484332) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307530437) (lf 9371900847131911159852) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 115461875310674) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393367) (lf 3342697) (lf 130855037943846) (lf 12416393367)) (node (lf 4094124077) (lf 1135009371618508858) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 963870381587415094) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371592886) (lf 9076437670186895654920) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1384489) (lf 89619861979152) (lf 1071965576119566406) (lf 1384489)) (node (lf 1728707) (lf 1080983764853276739) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 9372081014206750490710) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131196) (lf 6051207674188580175886) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1071961176731410574) (lf 783715955963707422) (lf 9076870056433054236754) (lf 1071961176731410574)) (node (lf 130306155323595) (lf 7527082322370501181480) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 107763146432548) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490065) (lf 9003083042754686468110) (lf 3490065) (lf 3490065)))) (node (node (node (lf 96217938927759) (lf 3195211) (lf 1062957275205697572) (lf 96217938927759)) (node (lf 135802505322675) (lf 963877534318641198) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 9150404811357684154414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 1157559257941311558) (lf 16577880275) (lf 16577880275))) (node (node (lf 156134677938205) (lf 3277173) (lf 1044950569250865190) (lf 156134677938205)) (node (lf 4228341815) (lf 1144024267454660680) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961290) (lf 1080966172667134010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238745) (lf 8560027915313891016712) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128105521160357) (lf 756694357796782104) (lf 1126015368717877330) (lf 128105521160357)) (node (lf 13423403202) (lf 1135043456478969976) (lf 13423403202) (lf 13423403202)) (node (lf 2105567) (lf 141296371286024) (lf 2105567) (lf 2105567)) (node (lf 140204578824415) (lf 8781388847497343172622) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 16174686383) (lf 1134996726899245086) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139655) (lf 7822338313941447966760) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 1107975676205760545) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522845) (lf 945838390623125526) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11879456905) (lf 3277139) (lf 9076707901557701165092) (lf 11879456905)) (node (lf 8120639541) (lf 981883685752750132) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 9371927869829187059758) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706483601589) (lf 1157555960211685458) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 122608365592727) (lf 3277179) (lf 909834888814346290) (lf 122608365592727)) (node (lf 17114325175) (lf 119857706909774) (lf 17114325175) (lf 17114325175)) (node (lf 14698569931) (lf 9298077857433082495048) (lf 14698569931) (lf 14698569931)) (node (lf 140204713140459) (lf 7748434226463977652232) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 163831125229578) (lf 1134996726496591896) (lf 8707773038774536716358) (lf 163831125229578)) (node (lf 114912455598217) (lf 7895981166252251250712) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 107761670037518) (lf 1990891) (lf 1990891)) (node (lf 2105593) (lf 7748434229762512535566) (lf 2105593) (lf 2105593))) (node (node (lf 1089971177462849698) (lf 963862690173468712) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965263) (lf 9372080988917983051816) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 127550328455201) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260711) (lf 909834886935298070) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 9740205152083120300036) (lf 3375413) (lf 9224443976037650251798) (lf 9740205152083120300036)) (node (lf 134702322573477) (lf 900814494413422636) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 7822320301741961707564) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 1157555958064201778) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782161559) (lf 3514795) (lf 945853783786012710) (lf 118209782161559)) (node (lf 8254873651) (lf 1144014371850010678) (lf 8254873651) (lf 8254873651)) (node (lf 9076798001593970114710) (lf 7379535399074901999670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1684415537923154006) (lf 1157562559697469558) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1315079681447600132) (lf 734170311808974864) (lf 8707809056576439468082) (lf 1315079681447600132)) (node (lf 1515681) (lf 1144030864524427348) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 1144034160575987790) (lf 16980353229) (lf 16980353229)) (node (lf 68727732019261) (lf 8560235080896750436360) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 4228243495) (lf 117660831105052) (lf 9002956974950468698186) (lf 4228243495)) (node (lf 129207314784459) (lf 1135024762163740700) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 1157555956185153558) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178761) (lf 7748542316153569624078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13691617424) (lf 3162439) (lf 7453286336677250744356) (lf 13691617424)) (node (lf 65425170161715) (lf 1144008874291871788) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206611) (lf 9150566939844758159404) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507191877809) (lf 130855037943841) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007063) (lf 3244399) (lf 909835981346619430) (lf 119309428007063)) (node (lf 4094074909) (lf 109962102161480) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 8043744286519220420662) (lf 14564368585) (lf 14564368585)) (node (lf 66528440295513) (lf 6567716504954852261896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57727112241189) (lf 981874338628845584) (lf 945866985576218698) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 1135026963804553306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 9372063002007264231514) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 3288719401) (lf 878304192522305566) (lf 3288719401) (lf 3288719401)) (node (lf 13758980293) (lf 7379517376979811090472) (lf 13758980293) (lf 13758980293)) (node (lf 1117020815994978472) (lf 891802894830452772) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293463) (lf 738672804811276310) (lf 3293463) (lf 3293463)))) (node (node (node (lf 95668115996815) (lf 3342667) (lf 1126007669988999204) (lf 95668115996815)) (node (lf 1107989974287311026) (lf 1116988376039227438) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 65426915254343) (lf 9371783754641110941742) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 945866977925742625) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 3277175) (lf 1062977062656868390) (lf 1302559)) (node (lf 4228309039) (lf 963882483530252364) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 8043744288718243676218) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 9076536749378697986056) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 828759099802157192) (lf 878297595049787416) (lf 1108013064836268136) (lf 828759099802157192)) (node (lf 57729259986953) (lf 1144050653250650179) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 141300398620680) (lf 2105565) (lf 2105565)) (node (lf 140204310388927) (lf 891790796242862094) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879653521) (lf 774711499381112872) (lf 11879653521) (lf 11879653521)) (node (lf 61028197556295) (lf 963862685006020648) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639371844329504812) (lf 97859890626593) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3473695) (lf 1098960780235423766) (lf 3473695) (lf 3473695)))) (node (node (node (lf 14295670937) (lf 3391829) (lf 8781596025174830497828) (lf 14295670937)) (node (lf 12416639157) (lf 1135006070465912884) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 6863008549512073887796) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205941) (lf 1157555961688080488) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 270365) (lf 3416479) (lf 1071964475399979058) (lf 270365)) (node (lf 9371806279240076607646) (lf 136350381572174) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 9298140907827865796680) (lf 1810525) (lf 1810525)) (node (lf 139105067229371) (lf 9076599799773481287688) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 4094009381) (lf 107212987154460) (lf 9224281872839343685702) (lf 4094009381)) (node (lf 128107132035209) (lf 7896017195049270280216) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 1157552657113350158) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 9076599803072016171022) (lf 3195139) (lf 3195139))) (node (node (lf 31339638579237) (lf 981891932425502760) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 7527082324569524437036) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 129749620146209) (lf 1957999) (lf 1957999)) (node (lf 3522857) (lf 1071964473520930838) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p42104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a29a8c79d0f714d3e8ef856c841f083c41087c4a4fb165493e534ba69638029a6c23d25194d2e12f824315414d26451856ca42b15b490a839895e31de43bb87750b1a1a2c2bb85f28f9f1f3c47f87c4919b1e6446645fd8ee62bc457680088bf317f42b785f8a68f0c9418d819490a323ac349c8cf10a11a3634985710d191ffe3ce87fea68b1de43bb85870b714d0e2c9834681b70b1c06d479581661f143ca87cf01b14d0607f879b8a260b1c39489030f361f5406e533f839e100c31948fd91fe23f299ec7770ef216ea909c65124254cee93581329047208c4748900a6731e743e553378aee15bc3bb8775045e1a2a99ac4550d114cce74e829f1c412a863b98a9f15420022930c65b24c14cc6086865d055e07ea997c32d006a0e62996ce8903463802995ce5d07be3a5a900c5950ca64802994c29f24614c9e15880d4a64b107443bc00710ee23043c35323855e0332990c0e9019d1e7e478879ea63f48e409a52618eea1dcc27c87088ff71fec9308350a63b090492d531b89124c423c2c8050f0a47be45391eea63305e48e6531783b204840af53158ede129c292854ea627239c41a531186660d6297fc40525fd4b6696c80dca61f16241a352d58a9e4b5421a530b8a9e4c2c3a5530d8a9e1d3c985d2cb11294c2619b8496a60f12fc0425305863a4c0e18781b0a603162c09452ff86720e12325c7790816192a2acc5570ab20c9a97ec7790c954bee28a8517068d4be632a86b2906720cc18551cd8ada47340b952f78b96184a97ac61f0c194bce9738008a5e30bb406652ef85e20332976c1f105614bae1988344a59b4b3418552e9824205a2973c10b02bd4b9625f8082a5c70ccc00452e18cb207e296fc10d03f215f400452dd8caa1ac296dc79d1141239e3cb88e6a5b3153c3e788ff112d4b5e280852525ad082616b8208a5af128c20a854f08624b5644b92d391fe21fa44ec79b113a153a406d06b08ce420a0c2c2c50a1e17640c283b3101a219e44f8866a5a309ac34e92cf86161d3c966c8312597242448348e591e61eea104c2b504d6079c18588e50411208647f8820a593042c95148e5904223fc41947d1898a1b82181c4ad0a1a10d443f88810f2a1e5c47287d10d960c0c06e4db99b7236d419352c78b120d12962c5c50bf54b0e22a8230a58316dc37152bf8b8a17da6edcddb1bba0c9a95ec8e910454aee32a8582a5730b3c11852b7850e020295ac5c50b0a160a959c2cf03b20c9a958c5910b2e0f52954c0812552021a3c4c3310f114abe14692a8a55b230440352ab866a0022954c4c325394a9e0008174a54b200c0ba52a386620022950c5c9253f19742c140c9820e131c064529d820e032294dc10d0011492e92587f2a533216443a529780aa210c3d4c8dd0f514a563a886b8a527242441343af87220eba948c33306a91d3e3b5874ea51f23fc3e7528d8ee218c4945c30b119a233c41b47bd8eda1dc42ee4789888a109a04ac0950f7a1e243fb8132a513237447a52878a9e222c4848894a50b16542c1488592122212941c8c725032424434527f900222e647888b8a3ff47fc902527d845e04aa93dd239026149e6452856ca4ef1fdc93ac8c10f7949ce19283130b9606ca423c893108d1e0e3c18006a4e30e748ff8176a4df00cc0d08176a4db0cac34d85a106a149ae90e87f08f231e4440552699012499e003878d8f1a1e2a932c7910ff5498e3fd835324c31e44424525f865e493a3d3c8f30f4d497619583e117f5496e3c08134a4b30cac3bc87770b7216ec1ad8137069e04c492bc84711261fe292ac35b0686391a929c5c924a31de43b98612a49f0d4c20e924d9082492e479887290b3237442c477b8ef6001a924c80502361e143f447ef8f221fba91bc7790eea48da923c32f0835491690e88009973181c3018cb8a47b07bc91e8818a487224c43c5241918221da91fc1a302e548f63c488a9065e15b291dc12f247315b43f988f3114948de1de85f2a46b106c919c8770f123012918c32f083a07bc917c8791126206a916c1a9026948ae09f8132a4533a541ef8e58a44f090c907c56d241e07ba3c0c7f30f0220540f75225a38a2052911c1eb102a1e043f981329b4709046d15221848607ba602c8a90ad9300e1038bff1806174c602521f9026487647887e4a4374864907856ca433081c0f65217865a47ea90ad1cb10b1484e3bb8775088e1a22908c56d03da483e454920d91822062905c337088a0d1a904c32d075247e490252078d3a31f2902c32d006e0e6a901c69b1a4948063bb8775043e1a2a5fdd1f907392fe63bc877517f62fe28ffc80923fb224c42e51fba3f20e6a5f7c8030f021fcc0984bb18ef21ddc3b98bf517de180c5d851f9a3aa21628fbc233026947d68ee8856a3e71ddc3b984870d6147c6035805c97f71de43ba85d70bb231ea5fccbfb0ba62fe28f7c32d0ad947b61ef860c98eb0cb43bc877318ea31dc300839ca3d71ddc3ba91e984421a2a8f3c11d000e1f94478877aa3cb15ec2bc8008a3c706046ea51db865a476a8f0c56d06a6477e45291dd91e621028edc03723b315b48e68176a3af237440251d58f0a474e453856ca3a31ac412c8496a39f15b48e6c8052397237445351c9826a471e40191c591e61fca8e1c32b065a392a8e0c1a31cfd105e1978416a37f0ffc0e6859f0c61) (q (ReplayFast.packedGroup 6 0x4ddc5504e79a4c604d2697ce9b1cf24dbc7234d2d9a5a1ba46974e019c023a341218e1c99571dd45508ca70dce32aa68fc6ed0dd62d9268eccd51a3e1ba468e53bd9d120f7c72953bba63217d266cc3a9240933563ba877319aa336c3738cd8a77300dc90a53b78ee62d9463b86eb18bd47fe8ff8174a76b181c3028b54a7670cb48fc51df8ada477c1a74cfb87a217ca630cc6119f6180c67c47cb8ed61f0c3e58909107a241c44588a10e9a13741ec854e918718341cc91fd11854ec629d8766a40f14fc24a4c7198ae481c63853afa38e05c29d6c0c101094eae086825503f60bbc0514389881e078c03e4387870e158c1c453a9880a145c2b546318ee218c29d3c107013a03e29d2c1c30c5d4e8e342851d0e714e863ba828b0cfa1b7a9cfc2c70e4d4d562c49354a73b163c1a1539b8b86186a9ccc3fb076522463b784ad0a9d036607f82b901b11f8e07184db11221f8a06ec0ff05860372394c76d0a1619ac39453978ca20cdc2238426a72b19543855393834639a23fdc7fb02654da63bc877706d64da29c5d239026522b6456856ca3e7195c9c548538cae47ca3dcc7b9107a214a9c8c50d0f294e3e46887b7913e1eda9c6c1cf080601929c5c7770ee61ac29c4c64d0d610ebe28183aea70f161c2c14b658ee61dd45b08b6500111e6e33183330f354e160c08dcc8f372d543ba87730ed200245b089ad147e03fc2ea879aa7070ccc1b68342a6df164c9b7534b820209f425a80af26961b2a9c0c9030fab227c3ea537f8c9a160a9bec36d005d4dee2c985828f3b1e743f1528b8b1a17d2319d28b0c654de61b6802c97932d543bb877319e216745e453779bfa3a141218e1a920324043cbc797110210ca1a2c59706894dd6163851326e703fc06e53718cb21aca3cac1010f294dbe3bb877508864db632886888f8f23a43e3536b906a0c2a9b4c5890b714c4e989830aa6cf1de43b98618a6cb1f1c47487b2a6c7069c7034825921220925aac7790ee62d445aa8008a69723b43e4c89f0f9147068e08dfca68b042c00452f38b86184a6e7ce511cca0f7c73f4d5f813e4a7269bcd5f1c5a0d7c71d4d078afe00225f9c7790ee6341c2cd8bf29a0f1de43b98d371a0d36762a787c711d222623dac42b01051e663cc87b491231e744484d95918e1f6648487d89a6b170c30a4677866219da686c573166715d4004477d8efa1f9233bc58f068d0c0e68683030b1a38f4181858d0cee1dd43bb8b3297ef1a9c40a882391e6236a181c6770eea1ddc34682211a1a0c0c3bc86890aee19342f98bf71046311605a808297ef1de43ba86770eee1a242bb85f316671a3411792f30bf919de2fe87790eea1dcc2b285570856111c33b8329066615cc2bc8b5516ca312c2f985d31ca639d470e8bad092a3a342328b32975b1ddc3ba87730c9a1ac4359868b08b208cc0fe8419172b48bc0f5477d8efa4d22578c7770ee6365243bc87708311e1e3c380069047367470e8321062609847468245154119de33185fd0eee1dd43b98769064a0c8433b81e5240208846258af1268e161c62281611cfa38046e7813f17ea2fdc5dd8bad0a1e0af413b87290d0f208c10646778d0e111c68683030bfa1de43ba934515424d2c2b885770c9a19dc2f98b951a6a4d8605a80809a6b15942ab84991a6a368a9a5c687268a4d6c9a5935f8eee1dcc359535b8eee1dd411793538b2a1a2a9a5c5fd0ef21dd49af92f317294d163bb877306420c4c12e825f0c9a365624986b08d0f111c68685fd0ef21ddc3ba87730ace15942ab86870706161c6258d950c9a1ac4359868b0b76125c11980a103fa08bc09b9345268e311470092231c394d163bc87750abe155c18d83130be617142e382b109fa03426cac5871896343418184470aca155c1908313092a097c5508d9519fb02d40534687888e343418185fd0eee1dd42b2855706420c4c9b08687268a1654900868b0c9a097c24a8cfd172a2a8492a8d358ef21ddc3b98d34a68b4d8468685fd25e638f26cace131b2a391a343c7790eee0c94190822f0d0e01fc01785b902c13436198935699fb155c2b284950ee6343467e8d439ca639d42328e8c86070c0c9a285650ace0e142fe87790eee1dcc19283211abe38b471d835f1a0e342c686859d1c7a2f4c6a18af0a68b15942b38385268934363bc87750ee634342e98d06a5e74d1c6224d95848a36526a2d2f30b7531163bc87750ee631149ad8d449a530a7c0f64c4b8eee1dd49a94ba789aa4ca25cbc5770d110c0e19283210eee1de41818587172e16ea5cace1d1d1a0c84189934a8607198c2fe87770eea1dcc3b485670aca0e349b18b9525e638f4625822f00fe4d942e98d471a1a2e9c694859b01fe0c0a625c7750ee64d649b285d30bae4d1c62553658ef21dd43b98d45268e31125f9c5a117e54d66085859502514bce1928321172f0ccc9794b9586660c9419092f30ace15941c687770eea1dcc5ca8e3d0ba6351c6868b9717ee166c9ac536386664d863bc877526bf16342f9935d8af600226a1c22f02d134de2ce8bd29a6b34dc2e98d430d3634d269bc7770eea1dcc6a3869b1a6d4d6e2eb8c4a988b1de43b98c44972b1de43bb85c10ee6350c5ca8bf31a0e16849acc01d1ac9368e7128da31c1531162e985d918894d5e22a9342a5870c8418d92c2a6ab0df41a153538ca6) (ReplayFast.packedGroup 6 0x207c8899115207e445c197813f030215b445288ab114623cc44988f10fe621e43f2922b02360464119824b001607f47f38ef5016a029c04284590856106240fc243103e3bec9e1919b2332060409f923b025e000c3f8cd9f0fe13bee40f8243278641ba40fc243103e3bec8cd9199030204fc84780031f974cec08d4efb84860cbc2b6922702de4fa240fc197048641d48379073065e489c2b6829502d6229445588a711e6224c46e88db10f222ec40f884b8d4e107439f84cd27e9207e22c846526224182006c32d001a207c8919045027e49ec196856d1156224c3c588a511e61fcc01b81a11ef604cc119824b1fda0cb4003800b1df620b605a882781d2028a40fc32d103e4474820813f030215b445288a311e623c43f987e52456046c08c824b001607f47f493611ded207e01b832d103e209c0c091cc904f00dc1968dad1b6215b445388dd100a05cc0bb817d0306209c124823b2091209e196931e903f00dc196819f1f9606042b688a51156229c45188f31126237447887f31162236c43c88050fca05d49fe823b049604b408d8119001607f440f8feb26c23be240fc2b5065a212c20e84d1054220b4413883d1212244c40f820d0d7a169434f87710e99212e232845d0d3616a42d283ff06c6212c484882705414ff60d08197245604cc7bc813d23e23be2824c30b05424a4c4184fcb8342067c0cc8197065a410c7a4856d1156224c43c8fcb27fa412412593faa0930cb42b688a711ba201445288f311b6411c2e48db11b5a1a9c35286c10d7a4fdc3279048a7fb0cb420e53fba77e3f029fbc73f006e133426887130e9a0a5448381751212060c9f7c83106153f2e22c8465262240f2006c00d27d63f2a91dc13f24754fae1968243006e4faa9f6c30b107a20ea847c243027e4e2a7e5c243065a423c843907d1f964c7a956c1ef02ee424695688189f9717240d08f55032e090c196856d244e2294455829511e6224c46d887927da13344348fcb08d21a9c352873f0d7a1c4c3279090a7db0cb420e8469277e3f2a006c243065a4fb49f7856d114a23cc3f9800d27ee04d29fcc0e900b54fde196856d114a23cc3f981a11ea2065c099814723e23b52006c32d0ada229447987f30486489c00687bb82d604d21acc06b007d00361969227052a090c2b688a711ba2014455889310f2229447987bb27da00dc0b98197034200347ab8359099a21a47e68469013241a606f80d486b30cb420e8469277e3f32006c037065a15b445388dd100a05cc0cb88bb114a23cc46d87f30b92003426693f50e7e1a9c350845908ca1af4099859d0bba1c54388857d0c9e0d6483453f58b921c3c38a85dd0c3a18529f9d31127e33f14434c0e901a91e4e1ac93bf1f8900360d0832d0ada22ac449887910ba1e2c45288f30fe600dc20e9205073a118c23283f307de21a448487930266001c0a3800ca7df090c9f6907b04860cb42b69227115622a414a8893118221e440c81eb065a07f404380d30856133420d53ed806e0cb49f5c56d27d3229445588a911e6224c46087f30f16206409981eb022a001a9f3c037065a481420e839d24ba0fcc231846507de4a0443e525d865a481420e841b075a117421a51d180d601628e5c32b08ca474245fc56d239622fa0dcd0c30c3e43120dac1b5062206e265bc03524b9314e65b93b518a54f9619587faa49f231c484880ea3a313549274cbb8eee1dcc2b2855723a132de65d87770ee632da9f1d3c907be35f29f0c13f1bb54e56195934e91eb1d0447a4d1d8eea1dcc9ca4cd599aa347c68e4cd796aa1de43ba8cd69a3b1dd43b98d1ca7bf107c3444cd799ae1ba469153dd9c3e090c74a4e519caa39647288e5d1a364f6e3a08b54a7b3477440a53d78eee1dcc35986b10466116469647ad905e1eb23d5c8930f55480e2378352a3a319648e886b299771ddc3b98cbb24062a8265dc6970d3a32ea68dce550c3e394a636c6bd0d49222643788cf111131a627b83a698a331443bb877318da1a64634484586560d4c352884511bf230446f48f7918223da65bccb71a354f2e9e58e94a7ab13ec38453cd9cba4f3474f53c9a79e4f2472a53d3a39e49ba9e8c7790eea319c2ea8c6aa6c706849b153cf87ce0fa472553cd88ca39ea9e5ce5508ca39da9e4c3e11cd121064798841069f0cac1a753c78efa047a661c7770ee62d5469f859d17d932ae6558d1f0eea2a8465586e9198533963bc877516aa34ec3748ce4a78b133420e52639b46210a8eac7171cf315b43789289114d34b61958e7898c31de43b98c6099c31dd43b98d2d1a3e338c3738ce09b47237445f4d9f91e21f9408d4d2d8eea1dcc6968cde91eb1bcc8ea88f49b27381c70f82411b3d1e36003878d0ff136463a08d2591ba22fc3074d218ada001c3c688aa9a33349463486031a4132e665c8aa0996f32dc34c8d189a17065c30c4bf59b2636446d182451bc12fce93187770ee62d545f98bf50b3e342a9e1c32f263d336e07480a891f34ed43bc877319ae180c66d480b90161bcc41788f8a78348cc20e4d939b46090c1258d92a4e300dc19687750ee631b463586e90dce49c2639c29f26392fd63bb877317e62fd2638c7410c1d314e3bb877318e231cc34c869718a531ce3b9877718e22a8434d8c72a77f03a40305377a4d205da45ec8f31179498e190831304be))) (q (ReplayFast.packedGroup 6 0x3b9410c80b5064e01dc014512388b24c423c5c78b0b3a0aec2ee50758cba07e25d6c32f21c2428432e884b106b119423490c31fb220d447fc1fd03f1106e8fe839c86ab00dc197841b21ce437c2e4856d23a6490c8eb88ff06aa05dc14a88f10ffb1fcc20e4355848a3f6c1978c05241a4d2490e856d248649e445091dd06aa106420e842b099a2eb414a87fd10d243147b38eeb87c20d4a5d6c1ed121307f404347fd83ce05ac08c813702963bac3fe90b486ab065c873845908ca1a6c1aa90c491ff0cbc602920d0ada490c93c88230b92483c0f58295040e43a432788f111e71a9c20e873f099a1c4a478c45908ca4c44862441b806e0cbc0c0841b239920d608c811f026e002c8598ee90ffb02d49be441b883608dc11f8245030200dc197819724f215b48e9934923ba2284411924323ae22ac90e8175052a079c14b8119023e06fc00587fd106a107426684d111e21a7c936878b06660cc485648f18f7a1b9439f874d27ea244c70193ec8f171ef42ce86bd0d7e1e2c2ef483584661164232869b106a20c47728cfd1fa520c622c88308837060401b832f0dca106c8e647cb8a661f2a474c2e325a1237619b80088fc703f43f148d781fe4b62461c32d118523561978bac919f17fc9f148c1895e4e4245dc771274922c63b7934a913f14249cc48938eda4e7a06dc0ff01b5223e14392b2907b1ddc96046cb8ede1b2a364c76f0d91035e07f80d68e971dac3a5474d8ed61d323a3c76b0e8d1d263b587488d8f1dbc363434d86560d321a8c32b06a101a6081806880cb040c032462d8ee218b2059c101016502b608080ac815f040405740b1820202c2392c76d0e491c8e3b687228e4f1db43934399865a0e621cdc32d07350e5e1968396873b0cb41ce462f8ee218ba3ebc83d0fad20be44f888e8fc3227c3f04007905e001a40ec82f10391f0641787c08f4b20bc3d247bf91261efa437c8cf10dd219646788649023233c408488791d2221a440c8e91101213e474884e911b23fc446482991fe20a2445c909111522be46088d69157237445d48a191e622c244dc8f111a9226647888ae8adb22ac2b6454f9142153a44bc89b0a9d225644c854e9073225c2a74837912a153a185c83906151e3e41b830a800f1e3c003477f8efe001a20cc32f08311076197841c81c303f407040e381fa038a072c0fd01c9019e081806686a70cac1a940e781fa039a839c541274d3fb63b993b09fd71dd49d147d18eee1f4277dc3312739382608593009c0b0434970472985821ca2483c1032719036628380d891b71dc499f48a986624d0a453c331261d229619892fa914712fc97f487f850e4c5a43cc331258d01f6084807c86870cc41a143a3866a0e8a07cc10501f119263bc86488c8f1de432346458ef219121a0c33106810d1e1988346884b0cdc2124423866e108a42ec771237d0cfe198833e86af0ccc1ab4427866e109a214c33708510e9e19a83a687430cd41d043a5866a0e92426c5c7246d1cf63ba873c8dc71ddc37141fb821a07ea3b3c7730ecd1b863bb86e08dbf1ddc36f46dd8eee1b7236dc7770db5049e08581268253042c09441238216048a092c10b024904ae085812a83ef04340fb41f5821a07d20f9c10d03e507e608681f88ecb1dcc3b247638ee61d8a3b0c7730ec11cee3ba873a8e731dd439c47378eea1cda39ac7750e690e26084838890770cc49aa48359fba33f477648318b920d56199861706aa18741ad85a28ffb37dc6fd814f061620d447487fc903307bc8488174901f1c54388478b875a21fa20dc19703020cb42b6920f114a22ac45388a9052a0a5c14d88f31126237446088db10f222ec40c81eb03fe081c20d884b0f16116423293112185106e196856d1152230440c81eb03fa229c46e88bb1156224c43c885d114a23cc46d920f05360a5c14a90eb0c9e106c20c86a70d4a1074215873f0d761334347856f0e25106e7028e0308c6119422e8469218e3f74199841b099a133c4348f6903360c2c43f883b0bc220f4482872488370cb420d920527ce14240cd887e8f170cb42b688a711ba22ec455889310f2217445288f311b60a540cb81810b92212c22c846308ca1174234880f0f16133426793f50e7e1a843b7883103362134199887f103e177a43fc3a9075621fc448c30b0a9e4b6c41d487f9bc64d5c704484d8ede13348648deb0c9e0c2c388883b0e2a20f42f088a107564c52418d3111ebd1e2e196856d1156224c43c885d0f16229447988b1032e00dc902925d075621fc00388ff0016045442683630b4e207e30e8616901f01149f384cd10d24c447e94805806e0cb4817902d204a40c42b688ab114e224c46e8879100a203c0bb82950fca1fcc20e480f865a15b4455889310f2217445288f311b640cc6d28da9006e207c11f8237114605f40c1830b106220ec484883d120e203c45081ab0fca106420e850109a21d3434f889107b60eac1cc48a3848a3efc11b823f065a15b445388dd11762014455889310f2229447988db1b4a36a401b8175052a0a5c4518f4703360c2c418883b121220f448388a1120a1f9420c841d0a0213443a6869f0d7a224439283ab0bc1228e3f293c510d1207e0cb832d0ada229c46e88bb1156224c43c88a511e6236c907829502d61f9442547f3899a034a3f2c45908ca4c44814400d801a) (q (ReplayFast.packedGroup 6 0x4e0a4862b046e439c81888f1065e004c8519331175a08cc10f90e90f171af4216d279068b208c3524013865e48cc20c8037085a1e2c90284cf099a0e646ff832f0dca49e48e98c05115a477447288a11046475c9068345218a0f847b38deb1fb609140f786a70d4a025c003835105361afc36080130d471f2c05943458856172419986a321d21af49638345216910b61d4832f0ada490c21684188d47172419986a2885b10ac216478b865e47e2216d2c1216908de31582370fc90f6e314817d0bbd08de1979279104649b411b83db214a37b45d68233043e1a9435e90ea87b708dc936832f180a48348e991d70ada490c8fe92791046477420c842b07b63f7412281eb0d4a07f435d86bd0f1643aa1edc41d099a00dc1aa90c725b60e641f08deb1ed108de936832f0ada490c8fe92791046477401b86e50b920f6c11b8d8d257a37bc902839909a2133c1eb841911e6204435e842d0d4a1a7c119876b05c61d3441590a7913a2442479c3db24da08dc197856d23fa49e48ee92431b1a4af46f792050b92193c2ca832f0ada490c93c91dd083210ac479823326620d441ad92eb213123ce19791d323ae15b49219279104600dc37286a70d4a23cc3b586c1052a0abc0ba81771bbe05f417393f69bdf0cbc20e8419085637ba6c6d26d07b608dc2e4832f0ada490c93c882311420ccc35188110d7a4b1c6b6c35b06ad2046853820d8cba083211bc32f180a48348e988ab0ada490c8fe9279104622848ee80370dca106420e842b099a134426788111bde0e6411b86bd085a1a9434f8245047e1dac3a68fd31b1a24441eb889c846f0cbc2b691fd006e49e48ee9243083a106421588a11046474c4558c05241a13344088def0732133c26885c921be0f5c11b8fdf048a35b211bc32f180a48348e991d70c9e165411b81ed02ea363e0fe8179025508de197856d2486107426691d3115649e44118295052e0a6c47987110e26091411b87150e7e363c6c692e0a1bf3f4c86482450c9e07bc14a88f29bdf0ea41c892c1215a480c7e848118856172419986a3102235b41228fdf0d7a4b1c7e8834586b60d126b6c5c903de1a9c14a873f0e1e184c38a861d0bb520461d492c11fa242e41228c6c87b749b419791d323ae15b48fe9279104600dc1ed8355257a20449028399099a0f846f58f5b1ada4cc435e82330d4937ae9df8869032e0a540bb4d6d9eb63dac10f8bac90230cbc08592791046204435e86a504664cc4951909890230ea4197856d248647f493c91dd0832437c21582af214e42642ca834687b71724936832f180a48348e991d70ada490c8fe927923ba00dc20c841d09a2133c1aa92db07324bec0f781ed02ea05dc11f823703fa0af40bc817d032e4efc40883e107b637bc6f592ff27da10b42a748119ade35b40d588110f1d4bfe864859502554bee197856d23fa00dc1cc9243083a13349a4889b23a622ac93c8823052a0a5c14d886925f61af4352869f03ce1cfc33787150e1d4bee20e84cf09a2133497f83e107ae35bc6b68f6b0c9e4bea97fc41d099e13442668def1bd643247af864f07b64bee388871311e61c5439f823725c3176c34f86290d7e224296dc0370752437c14a817525a305e402050df883a0e441a990dea58f1a7c2d1873f0c3a184a960c597068d49b6232926d06aa4af66fd909aa4db0cbc602920d23a6475c01b926d03da05d40fe81792567042c09592858ae60022936c29508ca0cbc2b6924323fa00dc1aa90dfa15a165c3f9839b248e0ea421583472159201635e866d0ba6168a3f2c32f0ada490c93c88230292104c3729033100a19742e482af266208cc3f288f28c570524817862b214237ee10e8bad8cba0abc0fc4831a4861062315d0df029240bc197862b246600dc5d6832f083210742688dfb1bee1b9493c91d3180a483c41191d7241a08fc11b817503da05f40c1883127da1a7c489874c8c570cbc919862aa4bb0e641ad90e387520d0a315c149205e437c5d6841d099e13442668419052a0d54861832f24f2474c60291dd104622ac906862b048a3f644348eeb1ec92eb62328355218520d633581ec8d47042c32792848c570a5c14d829521c217246fd8df70dca07ac41886a30e7e1d34389870f1222244c327871521c6080421693ed113a05f431585dc906307f421586bb0cd2438c3c5c64f0b2a1a3a1aac10b25c5052619783550292439c85185c90cba49e42b68823248623c4106c2af266208cc479414986aa00dc19786e503022eb411992790ada474c9a491dd1142208c92191d7115648740b981750f7a065c16f8831106a20ac6f6878b0292046420e820d2662426a106c35306a20e442cf85de82930b7c13582b5041a0a8435e929327de05240e185a48f17065c3728333246e1e2c91dc73f0d3d37b699890a48f171af4360820d0f1520ae9988dde8f171b0408c81bf083a13443c5420d856a0a8441592bd041920d699890a090630a54119832f08ca11a434d88351bda20c485291bf8cba07ea41ad0a10cba20d25d6c18106aa00dc19792790ada474c9a488232486475c455921d02e605d40cb8295175a46fc35286bd10964294875865d044207e291bc5c90c3546fe0c08037065e474c8eb8175052a4d2490e846508d2448c6f6cdf11bda3f4c84d865d03f607e412a824f03fa4f1c08c800b026e) (ReplayFast.packedGroup 6 0x471409a8243049208ec15092931b6e36cc9f75049a37e40f22d6cd97030605f43de81a1033e4a9c2d6824b065a49e44728823012e026435386a5020209f429b80e50ed637b63f0830a8b5b1ef46cb92a7032e060c0be85ad0b920cb43729279209237b487445ad8f7a4a9c0d08197065a49e4411904f0b920ccc1ab861727f616b4086929ea54f11642329311209d365e01b8d97049647241258469032e212e01b832d24f215b48e988232486499c8eb88ab10960a549534d978f7a00dc19691cd0342065c7e193bf1e951e4e6c682370f7a17243c98bdf2842365ca1d824b287250fc09a87f9108e490c1a8841906b650f2a1fc24b065a065c8749278a873092c1969438a877060c0be85c928422f7c3c987bd0dca4124a1d543d885621e2824c037065a49e48e991dd238a208c8eb835307c24fec0cb813502ee090c124823b1b6236b4824543b8b925084196903d048650e681e87bba4f2483c8e287ba9b2f363411b8bdf0f2616243de8d96a7f7186c39f86a704864feaa1bd1f5073943a641190e8a8631b2c473890c9b2f172401b832d24f215b48e988232486475c455817502e6207c14a819703420ea46cb939f28614fee9fd8f48a8633d34a1293f0a843043432e941697bf0dac1ab479386621ef4196845908ca11742348463243e473c5ef846508d2116401b832d24f247143c9816b253640f41218134a7e7068409a4bdfa43e1724196856d23a647f44558bde8f2749bc0bb8f4d032e1e4a8e4d1c902e5050e1d683ab27d204d4099819f028622429f4c249047622425efcdbb1b7e17fc01b817502e6207c14a81a1075a0eac7a6883725020fbc1ce84cd27e51ef62e48037065a060493c856d23a64d248ee882323fa490c8eb88ab243a05d40b98295032e068440f87bd1b2e2f7ca10835727d250aaa10c19706b650841a8942b9f064efc7fa5421832e48dc1b9873f0d4e090c096811b0232002c0fe8bad1de12f7e2e48181065a15b48e991d71156207c1d492430b125084196818124f2208c2b6924323a622ac01b91d702e6172440f836b06f2065c20986950c36185c39f92070b6a1a9c096943317bd365e125884a8f7b17240c0881f07560eb401b8173034205d414a87bd0bfe1164232845d08d2118c6cb91231f0638a47fa883725020fbc1ce9419899a21a26cbc5c90302207c1d485891b2e0d0a40fc037103d365e0c0803702e6065c0ba82950b920de41ba92510c36185c3ab861d0bba1c54a0c8d96a83721bc44b4d97a43e162438888a51b2e15aa90fc36b252108de6c6941b285608dc813942b1b1a506c11b90292862487c43c842b286b0cb49d25431865a4d3aa11d34f06a108de2e48037065a060411b92790ada474c8ee924323ae22aca1a93c786a642b211bc2370302172401b832d0b1215b48e9924323ae22aca11881f07520e449e3833e846f06042e48037065a0d6c11b92790ada474c8ee924323ae22aca189435903e50ce1c8841ca8630d34856423786b606042e48037065a0df493c91d3269247748eb921d02ea08dc32e864f06a250be772909b2192002c103811e846f0d6ca0b810d06a208dc84d542d88560d1aa15d41b1b1a50ac1ab836b204d50ae01b832d030215b48e9924323ae05d414a87fca853162443c8343096e146c2b5542789761b7aa12c4cd0839508e8fe924307320ea4a10d37b067d507e4148832a83b0a54066541b9b1a17241968465224640a42b691d32692490c8eb88ab243a42b43f294198afe4a8a3f2c589030200dc0ba9417021a426c11b92eb068610ac1d49247099a203a11bc37d0fca3b940f38236a82f0cc42c485828fcb0df4772800b0fca07f410390c9282b1154043541380163b8aa08c25f281f0a0c052540d862a06526c6c5ff0ba236340095031827a49ea6c6c5ff0ba20e3c20986e5001a19742e48037065a363493c856d23a64d248e288232486475c90e93fd041a043422c8465262240c2a05c6a50b4204caa03c295046607ea9fec13f030248ac08c8175046607f414a81f49b1b17fc2e8838f08261b9400685c9065a4ff4a058d8d280d502e2ff85d1071e104ca04c6e5280a0032a03d2790ada208c921820ca80b043495153fd8bfe17441c784130dca4ff40065403901e13341cd54018302047a9ffc1a102e54ff608692e2a7ef429c3a653e9883a0e441a953e780d600b29f1c0b5005d4f1e2158416a78b0d7c1a8480f82ea178414a880ea787165c0bc93a7276304dc09353a78752175c1a1835b0b4d365e0838105014a365a9d2c8310ad94e8e1f0839923ea0d4a9cfc343068e0d6c215939d86a24e669268418a72302d4014538d81d201629bdc42b08314d5e03e803aa67f0a9c99f53558c9e172438987110eb21cbc193534b82f249f29a1c40900f94cfe1568326a62f13240425315845204aa987c29502e9204e44d8812a603165c97fc3cf068d4bee0fe8122a5c30bd407c52db81360202936c1811bfd487e1ad8350a3f30024198915aa1d711942348fc4a1d31a9c86fc73f0c3540c6951904e9bff052c6f7c00b023537b611993309b1b119489948ffa53248123bdc7830ef6475c90e8175023e0a5447f4b9586da0d02479c2d30e7923c65ca84189057193c3968710903f05cc2ef8811832e207a3f2c1eb0f97487c08f462b85120c9a11bc00b023d0526198864f26f5)))) (q (q (ReplayFast.packedGroup 6 0x147421353f1865a473c2e48181065a474c9a488ab243a207c1d493e90fca0d5c1b583731e094fa685893c78b120dac1a152a7a6220cb495392150912474c8eb832d2692487493c91c50cb6423c9e393b303021f947638f29049648aa9e3d0e124da3bb49d9c36d06ad48560a085d1065a0e3c37290db001a474c93c93490cba475c8e2921d24294a9e19691cf2622448c1ab84b90b9249440c085d1006e0cb40ba8173052a065c30b861b0c3a192c205873f0eae0c8c2b592a70cb6138438887150bba4dee45c9348a54f05042e8832d071e1b9493c9349104648743538233237e0034858836d21af435c9368ee6a53f11141a05293a16e3c2c3be87e4a49f42c40d08f86a11f00dc19690b722b64ff4847521f88860d1a847d0ff216e423c8ad52158282174401b838f0dca436c8da93fd001947e632d8428a19301b401d462b81a6033c0418087054e0ab4082862a91ff23fc20e42378b9208da804c3e1108e0d4a6f7c037065a34826f5c1fd03d537469d983989b770f7c90a4db7880e191a6d9c2af01a5369609b84628b5b17240a444638c3e169a11bc64f270d06ae1b98356829b1eac40441438856491a0a0c141028605340d5823720b2068c01b832d0ada474c8fe91d7073605dc22ec4cd1b7505060a68237028606ac82c85ad1b6636dc0d1845908ca1174231904f1b4a4154948837302823b3a6ddc29501a50aee12580988357060401b814d065a474c8eb8173034606840cb9349243a1f940a182371f1a47c4785414d8286409c0a18237216e0cb493c91dd029a42b41ef81a588ca4f1a0a6c181006e0cb48e991d702ea0a542b6924322461ff20a1c237029a06940d582bb028616b46dd4dbf83aa06ca6ddc1a3006e0cb493c856d238a47f41cc83df049236ea0a1c2bb0346119423481431b7700dc196856d23a647f48eb8399073605dc1f384cd052a4fc47a64da9806e0cb430f92790ada474c45e91fd23ae22ac305839b02ee176c39f84cd052a1c54351414388ca36fc6dd846308ba068c1d48da520ca20ec7688141806e0cb493c91d324f647148eb814102e6060c0a14da5865a49e48e988a1117a475c45583629b2f1e440b94d3186da4baa310c36706ad0aee15d81a3006e0cb493c856d23a622f441191fd23ae22ac0bb82950b5a0e641cd83e7099a1c3c30f86010d4e092c5ef86208e1f176c30587150e1b1cfc351c70f0aee1c32310cfc910d23d4a2d6c1a3006e0cb48e991d702e615b49219279117a175ca19860c857711640d18037065a49e42b691d3238a22f48fe91d702e605f40c1921f08c6117415d87710c3e18842eb8dc90b5a0e6a15dc60b0d3a04d20d5c1a50dca06ac8338465065a15b4921841d08ca0cb493c91dd06a60f847ab856d24860d448e991d7104647144728dd1006e13342678deb1f9a092c04b81350d4e1a940998419095e00740cf827b0d4506ae2098bdf0ba20e3ca0441a5882600dc19686e5030249e42b691d326924774411924323ae22ac90e817302ea068c0cf819903561f9469881a50b32365c1a8835306b60fd41ee8da50bbe178431882bb118e4b2c949874d0542090c3534da58b12438a6cbcf1506fa4dec43c4d3183020cb40d5803723a6475c0b981a30342065c23284691f364efc80447e5827a37ba3c9c00d0cba4ff20d5c41317be06960c08037065a474c8eb817303464d2490e9279238a17441c786e5001a043432e93fd23f1053611b8037035640cc0a6902908ca0f7c19692790ada47748fe8d8d07320d6c0ced0e30aea4a8a0a6c237035640cc3c98349029a2f7c817414d806e08dc819832d0ada47f4268924323a622ac8eb9279117a22846d48da50c3e06943f2819d06c605f40c1839907360f64267814c89a313441f1839c8fcb1afc2d184ab08311e4e1a48da91b4a0cb422c845d08d2118c7df921f205e49e42b691d3114222f48fe91d711561e4c1b1c61f033a06940be818306c51e4e01b839907360f9c2668deb1e8d0d8e1d68362834b06943a2860a833b187c01b817502e617742ef82d9033a143c15d83638756053644888970d821a4c2d185a5029a0d8a0d5c1ab037315ec95141ab8f26060401b832d0fca49e42b691d323ba47f492191d7115605d40b982d9037216642c481ab172a0ea4a1694348357431c20e8d310732177c9d183d7038618c492781aa9a63438c1c8835b069906e60c08037065a474c8eb8173115615b48fe85d100262e540c08037065a474c8eb81730ba2004c0d381972692487493c91dd08261a541d494350856365c94f83470682164c1ad837706f63634322849b0db6430c0dc90c90d7a34c294fcee523a30f7c1a94ee5a18649b47724d9786820d6c6c693bf1ebd36361ef834c8fcb1e4c5ef8181006e0cb48e991d702e622ac2b691fd0ba2004c3f28b95873218142ef47e58ba2004c0c08037065a474c8eb8175052a22ac2b692430752106420e842b099a341c5ca87e49a0f002c93347e59dd2187c2ee83470e2a15c438847bd830200dca01479388d21194198832d2246431c2b691d32692490c8eb88ab243a1e4c68387e48f27060401b832d23a6475c0b981a71ebe065c9a4921d1fa6430c9368ee501d247422d6c4cf27d204d2124c24b026908ee12187ba846f363411b87930b5a365c0c1817d0f7a00dc19686e523a6475c0bb832d24f2) (q (ReplayFast.packedGroup 6 0x1e4e1f0819c89d7341c3f6426782ea42440f64263826a04cc0cf86a70d4a12c43a6827b286107d654781b984ce0c3c131419da4ba0d3a006c19d03ea00340dc9059066e13ac121929b207513ae19685c924f250bc22c8dca837306e427581f5033a22a4833832d0ada211c3c98f571baa374c32d9279238a474c455885923ae00dc951810d0aea411c1218135032e1ef466c834321c610dc1e493f10f76203a3dec65b06b60d4422c805d084a47e4037843727e113ae0ce81f509d61ef266cc427067e133466c44eb865a15b442385c924c217442758ed10496090ca028fc11b5e41fa768c5c9065a15b442380370ba2474c42c84eb24f2508476892610cb64d2444d88a1238a04d4099942f032e051c22c842523f210ac21b8443099a48141ce83a906962ccc30b880527e2485476e54218b9249842c4887928420d0c21e843707520f241cd84cd23f21164a17824b04863f046d784850ad550be8e2943502693b4619691d31156475c951810d0aea410c1a1824307521eec40f44eb8b92498432d835b06a2116421291f9087a10dc19c84eb166615ac6dec40d00791ef60ce88a903ea0cb42e4926124f247143de82d920ca36f47e2824b026604d409b814703423b449f38f4c9b7b36f483fd2a30aea0d0c97583c90a3610dc9f8856b090a47e23dec5c9180a483493c91c523a6475c3de90650b92498483f8fc5049604cc09a8147032e068476891f11e9941fe6de907f1e9a4a8c086903d048604cc09a8137028e065c768837b06ee01ac9f88059005202748fc507f834249bc09a8295209308cc12190488f7b36f4930837906ea50843de903d052a4882006c1f50282414c0fa819d11520504831942f0ba24a8c83f832d23a6216493c8037071e1b94086800d06b617248e2858928420d0c82083a904860e6409a834b286b065c874542f865a15b4423814106a20d3c23783e11f8e3d44a179405208150be93c91c5048604d4a04c197277d067645481f5206640a40ce9026a10301ac01d419d865a050481691d310b2172432d9349113649e4411908105b240bc0ce84cd23f2109c22c842b088640d435e866d0d3e1c5439f8708833b06749025081865a15b4423835b210248de22c8350a10305048168dcb89f247e21a6c35b28120d32454c8a903ea372a7e6c44325d5372e840832d24f247146e5905906ae4c6c1b5836d1f9a4224a178edaa1bf0ea49534dcb865a49e441191c50b92372c98d93111f86116412581350d4e065c86f47e38a561f8a6e5c32d23a6216432d85c924c2174401b8dcb073613341ab92370672109aa17c24b258f051c099523796664a9a6e5c357065a17245ef83a91b9649e441188a106b60db49888459258e1af491b85d70b4e051c90f8edca46f17241969279104622848e991d7006e05cc0cb92370e7e185c30e86a7025a169a6e5c5c924c2372c95350818282414c0a0907f0b921744196838f0dca49e4450882306ae4c441ad836b08b241ec00692c7021a1af40a49080915307d481988a9204d500e2208426915305048168dab1b4e17245ef902f065a49e441188a106ae4c441ad836906ce116424092c70ad61af421e83cf115240d290fc593243d4a9e32d8445084a109c1a0847506ce4fc2949c24b04863cea75fc2431d7d3b9e26687888f270f8465b940306a50b66222887883eb05040fa8ee7030200dc196869505b2474c8eb8859115605cc0cb81a1254e1e4c94991f11f1950261ce940388b213348fc53f589f2196c21352a7830200dc32d8589254e0ea41cd85df099a18742138339086e110c2de85b9051e1b7a953c58924151ef69f892a685b305040fa8ee70cb616640c08037065a500c85b8de30b92474c93c91d710b222ac411817502e61ef414a819705b20eac27c91f927ea1c4422c873f0e2a1a7c35385dd04e208cc0e181fb251a0a5c84c54038cb60cb42c4844523a6216421384cd240a0ea41a353eb8b1220ec1a38443285d3b9e0c08037065a474c9a491d7243a05cc0cb8ee7249e42c43f2908fa3e23c12773c181006e0cb48e991d702e6065c9a4921d1dce436c3f281a11e4647c47d54ee7865a4d2490e85c9284206041968ee70fca474c8eb88ab103e0ea441d93eb1ded3b9e0c08037065a474c2b691d71156207c1d4883b1a0e3b9a0fac32d03ea196c8e992792692475c8e2921d0f26423c27c865b0f114ff63898711084e10f4221873d061a1d9c29f91f8a7f7102c25f8382a7e31384275856aa54f196c38991f90a7e15ac21e8426a42b103c31f802d00560a340b04b3386460c64084819500851e4e2e4865b065a474c45591d7030200dc0ba8173032e0a5430b861d0bba1c5427c871083eb07d40a085d1006e0cb41c786e523a649e49a491d7238a4874599914d0f2642c2599c141242a17441c786e506622ccc94d800c966743041968331030200dc8e991d702e622ac2b688470b92174440f83a9254e2ccc1a152a7832e0d6c1a783e10c2e3d8c325806d00b907d698891230302050419692a703ea2f7c0d5929283eb0cb49f891cf03e937966838ee283eb122432d85c9030200dc196817502e60a540cb8de523a649e49a488591156208c90e87bd246e1f941d4873f0d4e08cc125812d048604640fe81f51fc620ec75f4de5852a0d5c24084750cb617241b7836b24a237942b584e10e22) (ReplayFast.packedGroup 6 0xdc0bb829524f247148dfc1350466090c8df90f8a4fb00342cb926100260eaa930c19d047642c23fec7130e161464454446b87de4a0c318423b8476004c01b832d23a615b48eb924302ee0a5423287fc8477004c11d846b001a162c1d5525d821649f23f9c243025d11ae2358013001a00dc1968e3523a649e49a48dd523ae2164450889b02e605dc14a92030fe6481290ac10b250a049a901c1790bb2175c89991390d7a1694337813725f543a612181eaa1af1af43374e35801a042c01b832d23a6475c9a581729b1f05cc0bc8127026e04c22b0c597048604bc3fa87f723ae48340b98d8f03d50eae2b083aa88d708ec009846a9bd7165c6f281e10686207e20392fc8ad30db40b3446b88d6158609b832d24f511ae0068597075700dc1969319024d0a5e2b0856902120f5401e423b833a3754856421188ae020a009cdd5002608ec108819d22a1098e0ee86468423065c1318deb033e06640ce85c9001a162c19686e523a649e48eb91c5052e0eaca17824b04210eae2c5846f0423084409b813304664cc487c4211806e04a40938179059e05d414a8e391c6a3fe487c8187237e084412a8326852f0cb4602920d24f2208c8e2856d108e474c455885923ae00dc12190e902660eac22f846b026e0f5c30d873f0d421dbc13d8129024e07f40bc81e9103e0a5c1d68e331121430e0fe81288577090c0998137057537ae0ce90b084c70674898423b801a065c009858b1baa08ec6f5846521861664006858b21ae098c232832d0ada49e442391c510460d441ad920302661a9409b86bb0b7d480e119824b26623fbc9df8f7c84c71b9413150df91be1fda131c24308ca0cb42b69279180a211c92191c5104648341a8835308321a940f583dd0cd2098a86bd2c9216d430e01b81a127460ea49cf90b69bd7067489b42bb9bd604a211dc1970b920cb42b69279108e067415d84651dd6430ca17823b0466092c9988f71277e3f8a861c32d0ada211c2328eeb24f2208c2e481970c361cfc35382332662423e7ae93bf0e1b42641228fd0857737540ce8197211e1c34196856d0f7e3e0c9df806101be0aec7fa508f833a068485640139baa004c0ce8197065a15b44239131216206847c3914d277e430c1a8835f211d430e2378ff887570e641ce83531c6e38cc1d683ab0a4a117c94384daa0ff04dc824c233026508360bc81748027067410681970ba20cb42b687bf002606847c693bf00c2037c15d8ffe909702d4015420d833a174400981a1032e0834196856d0f7e003434a884b047601849df80df01de0aec7f18bad26620844132484b88d21194a15420d865a49e4411856d248606742e88013034217240cb9049047608347b8423b865a090c11d884aa09306842328f82a05f08cc12193311ef10aee23482ba9dcf11941a84ee5a59a1d3276ac179261d37e610f81f69bcb165c32581e103ba049a6eac3550019365e30b8b9583c60172386c00d02164a8c856434d88561334923419da59200320a0cd9710bd00360068b95065a15b442391d310b206740a0834d006e1c348274dd38732175c3064b95801a0cb493c91c523a6368c42c91d7033a05041a685ff0ba200dc34a8dd302e605dc14a8dd5240a1334951857b172937562eb860d07be40a482481349ba70034196856d108e474c42c819d02820d3401b81a30e1a40a26d3c60716674c4422c86a6833b0674006832d24f247140a0834d204e068c98d82491f851e166b685a2833b00341969279238a474c8eb834d006e06740bb82950f0a36a45ef902f026a08cc12191bf20851e161d481410ba24a8c1ab8b330af60da41b392611baa10f46e9419d801a0cb48e988590282196c1a681970346069c7a38dab1b4e067490284cd084e10f421b805d00de374a0cecda71b56437a0a0c34d001a05043c2819d20c535560b987911189067601b83df20a60cb48e9856d10b2368c423819d20f6187c30681a320591e161a68141205a0d340a09053069a050400692a3034600dc3c28173065a49e4450857517be41ec6d493a70752051c9c18ed4869b00341a68037065a474c0c091d702e6069c0d181970ada00dc7ae832d23e237921a6d07f001a35541a64b958cb64ff21a6c32d23a621644558da30ada211c9a4921d030200dc8eb817302ea0a541a64609888a10921a6c03703022e541d481a3069a1824386c3df073a13348fc845923a11826951810d27d50d3601b8181172a0ea40d381a3032e37e41a6861f0bba1c5477283df073a1824266870c9dcb47c47af434da1860f7c9518575069a0d0a6fcc65b006e3b941ef8ee70739355683f800d006e0cb48e98859030222ac8eb8173172a0ea40d19349243a2f7c6fc926d088a196c213842527660d0427084751aae35541b38dd29bf337f46fc92a6a0ff00dc006832d23a606048eb81730346050483f90b0a12350647fc507f806e003419691d310b206048eb8173034e068c0ba856d108e050483f8295006e0cb47b190c107be480c1ce94191fad41fe01b800d065a474c42c81811156475c0b98b950752068c9a4921d02824fa486b92a30aea4e0a823c37d10f13b760cb81769da348343c34dd58cb6109c212847527e1374e9f8856b090247e26d7c53f0ecd33663898709059a1cf2454c2d10e79203e14286de8f7b0dbc1ab47bb8cb610920cec5890339))) (q (ReplayFast.packedGroup 6 0x2cce1968b331c1a2d7e0d1931e96670cb44568c0524ca490438c8df50e37068c09a471989aa1072362ce691d2e39dc350c32d0c4713549e043e384661e9499e858f26d234d41f18e691cfe3a5419691eb1d221af460288df22461a921f1c23307c61e94199933d0b1e33ec2c185c50eee1dd431191e91d39188e3d2933d0b1e33ec19985830b8a08cc1f186230eee1dd42af85570d423a6c697868b26de135410681f109fa33949da8601276d1a863a0832d16661e92311c7770eea47a473543e38f4a0ccc99e858f19f6160c2e293690eee1dcc63283e31cda39bc35e874116be31ba1f1c7a506664cf42c78cfb0b0617143bc8775065a0f8c74f80370d7a22b4602934918f21e4446f88991ba21a841d485f902f205cc30185a306b60d0a1f1c32d0ef21dd46378d4f006e22b43c8820d276a31e41f181770d8a1b0c14e86230dd218963008c7a8c471da45aa8b650c4a188c38c871b11210836196856d23fa22b43c880370ef21dd46e8839d0752347c10685f898df1af43a086a111be3012632ce651d0a3a1c19687411667301446f8b32989f0cb49dc4c4d806e0e625d9cbb3189a31ba5d9c6650cd6313a2b4d3690eee1dcc63e8b55064a0c842ce859b176615a463253dd9c1a3a7c1218e26a4670cbc919841698b3316462dc7790ee6316c62f53bb8ef21ddc192832102c2057c1b985b8989b199c6264c5b8c02316a99ec57f261f4b8c3d252719d0e1d047424d939c0e08cc3bb877327ba364c24986b6a40748bc9234dcd8fb2038a6ddc6bd1ae349e445085a89ac31e3409947a58f4a34d46e68dbb0b0a39547038d711b0a1ddc3bc85bb0b7247c46b04d71a79235c271ac3991083210442b4df187ce0f7c6bd4d71a6c64962467c1a7034635c23d2c7770ef236ec2c285bb0b7237346b0815906fa1e940d188cf1c591e966dd85850ef21ddc2dc85bb1ac237348f887a5238637c41ef8d71034e49c471a8e0c9ac31de43ba85670aca0c9419083852406057a3d2c7770ef236ec2c285bb026e16e41ad8dcd1c964c3c6e1933d276a069c6be91f100ba3584031800b003e0d3c3d28848a67b37346dd930f1c9616146f988cf8eee1de42dd8325064249640af91f1119d4c3e3bb87790b0a16ec2dc87750ace15940ac8385240706441e885f8a39b068c8e64dbb9b76480c67dc58f0ef21dd42bd8cfaa57b0f4477d5203a54636ea8f6c4cd052a1a8a8dfc6e723a62164817c037073938d601b87790eea17149dd4c79a76a1de43bb877318f2180463e4dbb9b9a38c46f185650ace0e0c6e68c611a6e470c3bc8775006e36ec1d485f902f247c48e685650ace155c6f1855f034e13426ddcdcd1bc6470c01b8dbb1c59378e69a8e409bab1164a114c638b8e0f141d14c618ef21dcc63093b518c618046324dcd9aca36ae2ba92aa9acb1de43ba85c7078a17ca426c58f1099355e6b38e7f028e381a6a8c06b1aae35446d581471b99355e6ea8d65027e355a6eac13d029637f269ac7790ee634d26e9c5c70745369e2c2933c9af30a1437047f38cba4c3a387c1d70c8d1c3630f937b0bbd182e1f381a707b113466ba8d790ad5133e35e85a4895b0d6c2de43d9806e0cb48e991d710b2368c9f4436385e60696141825e833b0694009832d24f247148e991d7033a00dc85881a302ee0a548df41a580260cb48e98da310b2475c00683630b16067401b81a502e6374c1ef83d9075642b21ecc1a5033a4c4422c8013065a15b4921803723a621646d191d702e6374c1ec8177052a060c0be84d124f2208c455860b240a1334267870f0ee21804353869f04660b5c1389331083212b44488de30486383a305c32d0ada490ca1941a580260cb493c88230ada211c8e993eb033a00340cb81a31eba06941ef90ad1b4e08cc9df93310e1906961aa81a486c7004c0ce860b065a474c6d1914d21620d8c30f81a323d90d8e19692791142474c9f58da31156475c01b914d1c6e38cc8588f870c3e068c3068da902e60f8c1d4836302f21afc01f85a500d6051c782460b8fe6004c1969349113649e445091c523a6368c42c91d7033a003401b8dd5034605cc0bc8dd307be182ca0281271c6a04dc901812f1b5208cc998910a8c1700dc009832d23a6068c6d191d702ee0a5493c88230ada490c9f5800d075615bc2b8931106ae116425c860b284a1c4a305c4590bfe1a5439f853f0ece182c353849905f6187c9df902e9bab004c0068dd528320f7c95e5419865a15b442381a5834a42b26f3c3df07311fce009832d180a483493c91c523a6475c0ce800d006e37546f381a321d205cc3f981fd02f2423e09b81229bcf004ca02908f026e379c1ef90ac9bcf00dc19691d310b213442b688471bce11941a9508f83ca0cb4602920d23a64fac8eb800d006e049c094817903fa05cc0f58197211d501600685732689379e19692791142474c6d188ab10b2475c01b83991bc6379c859861f08c616942588362a7b34f640f553fd85e609822b0c1a30ac14fae6d1885923ae00dc1f381a727d3374c0b953b183420eaa9d3c44525814d2e1218132a633092c099530f843a07e297dc59702f204ac0fe83a90bb24b042158670a59b092c79d52a782f24ec2009c013001a4a1e08588dca50b09140f7527d89f21c4a930c06d02cd08ee16781d1064d004e11d927d24c20cb48e991d70026) (q (ReplayFast.packedGroup 6 0x1b941ad820d0eee1dd42b3855f0aae34d4433861f0bae345c1ea92eb1aae13f469e84d5115a474c73b879110b22d6a6abc42b0ace157c10687750eee345c1ea832d26de22b49a491d311361e4442c866d1d222d6e3bc8773006e481468f8edd0c31219e3bb87750b362d6c5ab8143041a355c4338e8d1a8f195c8f2858290cf0d6c2cd81431aae34d40e487770eea1dcc6a3832d07fe08342b3855f0e82301431788af11a2219c68b83d525d64dbc215866d1d15219e433820d113e19b4745936f1c7935961a18e3c9a6b1ddc3ba8b5b16ae1dcc6a3820d1a6a355c6b28e8d0e8234647444d658dca083432b85831a32173a6abc6e5041a1ddc3ba855f0aae39d427e84d51a7934d6196861f1a6a34fe9bd85e09a6b0ea41a18e411a330cb4680c8ad0f2233fe3bc877319f700dc678cd0b02e52e9609081948287050c71844d3a4020ac20a1c20d1cce352c2cd83ff0dca0d6c3bb87730ed2157c2ab8cf10e3a1c7c38b8143178e39ac9b78c0525d6398c27e9241085634fc5d284d326e6106494784a5107133c61068e670b361b941ad87770eea157c2ab8b59115a30149a4881d115e22e4975842b0cda39ac9b784fd1a7a347c1a183a90bc205e4678812b240207f40f68e1699e3083473381811b85050e1068e670dce1c5c5e38e6b26de398c602924102864baa673c2431a59335609f81309997475c0b84cc3a482491a362c0370d8932ae2af85571953107c27e4c7da40607b20a0c037028131ee93288b698f316342c14c77846607f40fb4c75826e430a5f5c5c30b0505060a08398978f0cbc1968e6326de39aa5e2cbc5178d2f2642692e2841b08343bc8773064a0c4c97981b2909b1de43b98325062615ec4264bc79792347c6614bc58ef21ddc3ba8bc51a3e1b9c6768cef0b3a2f1a5e2c77519ca31bc2ce8beb0dd22f12637c7770eea34f43748ce698b71ddc3b98d3f1a3e33c262bc7750ee6332c68086e919fd2fce9cc835297671de43b983250626213630981b28d3f1af434f480b908e0d3a3d2c80b02ed1e6e14a870a841b08344268bb30f361634721479b97661614106884d267a1e943cd8bf31c76391c429935f1c7208cc19788ad24ca48ac6f44bf397661614106884d1a6a390463c8e3a8f371e94199933d041a171c3cd884d064a0c8418d83131b712ece6b2820c835306a409848db9402283c30189e0841b1dcc3ba933d041a171438587090196236c3d283330ef200242ba85f30bea00e402c88cf149e0f8e532860114b508361f1820d1c912ec60d18130975f00dc8eb885902ee4ed41ce48db87c6378a3cdc10b0b22160a106c3e31a6a083472046c5883605da2b4c8fd10710836106810d261d158608688dc8607236c9c78906841b1b9418d831305620f8c3d2855f0aae0c0c106885309fa158220dc41b101115865d88e3086070c6c1f187a506421a543a083030ac215a41188c7515422fd498d8b650dca0c6c18982b10eee15942af855708ae13f45d993b519a915a63d28333267a164408585830dca0c6c18982b10e82157c2ab88dd09fa31bc9db4303a67a1e94199858d0606042c99b858286071e9499e87770b1a1dd434586890ace15949dd83030f3601fc6d38bf3007200a41c645618e821b9418d831305621dcc73593330d890f8e190831307c6316c34a825f0ac2316c5d787a506664cf42c78cfb0b06171418d831307c60ac469a87770abe155c2b48d931c3e32ac14f84fd19524dbc35e8e908ad3316c2b08baf0f4a0ccc99e858f19f6160c3a08c6f0ad1158662d8695175e0f8c3d28333267a163c67d85830b8a34d43bc87770eea3a5c7138e6f006e31dc63c93dd1c1a3a740d186890d16315c62a92c30b3a158263bcc5b07c61a5463ac3210626097a62dc3e30f4a0ccc99e858f19f6160c2e283210626316c74f935f15e2097262dc7a506664cf42c78cfb0b06171418d831307c60ac469a8c751d2a08367128e6d053e382c0d18c5b041931d61f187a506664cf42c78cfb0b0617142af855710a613f499e87a526be08cc4298bb11c2e398c14f923c98bf1a2421588d497634cf43d2935f0ee61ddc35884590466214c69a87790eea00dc5d88e771c320a7c956881903de4ed40bc881b0bf247f41d48c4c976300dc26a93291c3e107443a8859073a4ed463a4baf8f4a0ccc99e858f19f6160c2e2831b06260f8c15893690eee1dcc7328e1b1d0e2ebc742885326be1ac4739823308b22e9a5d7c7a526d2386c743829f1cca34d473f87730e821b1662f93b504190f8e3d28333267a163c67d85830b8a4da469a87770ee6157c2ab83e30d661b1473f8e651d0a3a1c8e0874111ba13f473984d518ed1b163d283e30eee1dcc99e86b30666163c67d85830b8a1de43ba86c5175e39b474f8e0b065a00dc0d18569041a22b4300879118f61ba40bb4baf8d8a1e941f18333267a163c67d85830b8a4da4192832118f231f42b487411d3a38349008ddd02c204fc5d88699175d31f6362933d0f4a0ccc2c78cfb0b0631be2e293b5034631ba63cc6bd166531be706820d1be52cce63c87790eee1dcc68c46c59a6a1ddc3b9933d07c61acc3d2858f1cd23a5419691eb1d221af493c88a106ae4da41ad836d1aae16a21f1c7a506664cf42c78cfb0b06171469a87770ee60f8c42986b108b208cc3628b331cc637cc632c32f16bd) (ReplayFast.packedGroup 6 0x49442e48e6f0b4639ac38b86bd0cde16a40fe8137025206546e18181188d168e0a18e4b118639b41068e67238649e48ee91c51142316c6618e690ef21dcc30c85a324a21724737819723a6475c3bb87750abe155c3448cc716ca174c2ea85fd02e238c419c82951a3e4dbc27e8c56998f065c7368e4b1be604d434e83509987083473381430c3e168e5aa85a30d2e0d4262dc20d1cce1de43b985770c2649e473488a10c3e168c5aa86bd0e8239ac3278e6e9187392c1068e672386050c3bc87730abe155c18d83131186316c2bb86550cb2195c30992791cde0ac427e8e69114236945e24c5b8eee1dcc599d2370d61230e8e1934e82fb0a7c90741438ef21dcc0a188c3064a0c4c0be8c5b03662cca62dcd6d02860d6c1068e551d1239a4720835f1ace0d0c1d48c5b00263a5262dc0370eee1dcc19283130caa1ac422c93a3189336145e3c1b323e1050e6b691c302860d6c7378e49178e4bac21580371cba30146e8924126560d2c92884190af6237473d4c3f8c323a5a5e3c3a9068639225d4c7770ee64dc25d1ce270666081c9a28ddc97434d8c6c2442d848a10b25cdc7750ee622b46028791248205dc8f6841c96d70c84189885309120982461c5c90c251d161d493831c911b06106832506420c6c1898e8f0302376a1edc17900750d760ca803a82fb16642cd85a116d64b8c1ed87730eea05f4266835d0caa479438444d1834e319a210c20d0ace157c95183d487b70d748e185990b3616845b5814306b639bc724833125d610ac1a183a91a8e00dc72e8e7b180a3744920834b08310d768e1859b16aa050c1ad835d1c923a7c97586bd0d2e10ac6028e9d24824dbc20c8e7a86bb470c0be84cd0b362d543bc87750ee61a8c14a835d0aee15f4327865d07b6184c46143db8d7a1a649078e2086bb1dd40be84cd0ee61a8c14a91c30b362d5410687770e1215e42e488c30d7a1a641ae8e531cae392c345800d03fa22b4900881d03d238521aec5790b92230c1af835d0b362d5434b86c10ace155c3ba817d099a1dcc3518295238612c41ad85990aca157c4569279269215b43c891dd117247f41ed8421006e3bac0bb8343032e34dc8f884d087b72d54294820d0ed20ea45cd8e671a9639a42ed83db0bbe1d1428282c511212e6e01b8eeb073205dc1ef81971b0a47c46b348c38b362d540be85290962050c3bc87750ed2353c7368e591d2a48a401b835d24aa348c1d485051186227417389110e952dae3bc83250642042c0b08a0082fb08340be8e672412316a1cbc3a9242d05f62cd8b5509620d6c2cc87790eea1da42b385650abe155c5cd8b4d269215b445c91fd0bb617741d483fb068635240be8397075a00dc1ce85330a9e4d441ab8d371c5a003c65b806909a201ac5b5439786b60ea41cb4b9b86b62e6c1d485d9068638c45cec32d006e22b42b6879123fa05cc1ce8cff276a39025cdcc43028639bc1ad820d0ace157c21083d525d610ac5cd8e6b178e4dbc6028cc31cc52e6e21587770ee61af473686550d62116422292331cc510861ad8397868638c20a1c35b041a1de43bb87750ed2159c2af85570dca050c5aa8c3f17461ba4373871d0e3e1c5c5ce8ba10962331c1ea8ae31a26333c27e856d019647f45cd8ba90a6e10841cb936d1cd50e5e07f839707ea4b62210c7790ace157c10683d50aae344c27e8b550eee1dcc2108cab0d6231246884cc7978e4bac663856d23fa33449028e6a99a32f1c2b691fd180a4904215936f19a2116420b92051cc533465aa87790eee1dcc69586972712491c6974cc78dca157c2ab84fd26de39ac621c037242d2e8610687790eee159c2af85571a72345427e83d5088a4baa5cecc3f17461c5c0a18b550dd21b941ad87790eee0ea42ec8b9d19d6310c1a1820d064a0c6c18982b1032a48047214b9d86b6050c1d48ba306862d545ce853316aa38c419691be973b30fc1ad83a917460d0c6a484b107f61c743b48839251e1b940a18c3f16aa2e8c373871d0e3e2e8438b855f0aae13f45aa87790eee1dd43b98e430ca21a249b98cab0d622e74624c6971c8d2e863bc937317412e8e61f814316aa1b943bc87770eea1da42af8557169a35042588c4909fa34ec29493491172176c2ee83fb0a062e8c637c0ff05864b62624c1430ef21dd45a588dc987f050c372820d0ef21dd4733832d187e2d2c5a78c491a76135468f88ad0ada39d4676879123fa31bc74686570b06316c2e783a916b531be3ba87770ef235045aa86e5041a0c6c18986bd0d323a2c663865125da1a2a624c7750eee1de40a18c3f1a822d54372820d0abe155c27e8c491d1a1af434b8e8b1a66194465586889893157c2ab84fd06b608343bb87730cae1ac465592eb1c7930fe1068e670286219c5aa4baf88b21072433c0370dce1ba4196820d0ef21dcc45691d30f222ebc0bb8d0b1d11050e0a1835b10ce083461f8c490752359262dc35b041a3592624c32d0ada47f44568791006e08346e88b5b06ae4ef261fc59b0c3e175438b85d318921ba43738d350dca08343bb85670abe155c192831b062631bc1589201032a30fc62d8c2e98df1b9410687770ace157c2ab8cd118de316e1ea936f09f93126372820d0eee1dcc2b3855f0aae0c9418d8313189217f40ca83d51a6a48049b782b109fa316a69acd191d21219e0a1832d0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x6c468680db0b9e083473e8dcf23824f440db48c39a1a1de43bb85670aca16ec46185b895e334343bc877715e22e82461c10b02b2230a5d0cd0d01b637f2524d2a31c7506de73f820d1cfa0c941898d7f036e069c5244af18b762bc40ac85670b721594964838495e334343bc87770b7216ec192832102be0df46f447fb88de092c3fd4aa1848207aa524c7790eea31ac50bc1410ba6319a467c8cf174118963c881748b9f173c5e486248b9f18940cb85cf1be634343bc8777064a0c4c72580db036639942dd85b9026e0d6c09892510ff215ec42383511492366450b93f88c4b18946f99367272518966f985cf1a1a1de43bb86251c96036c73285bb0b7204dc1ad81310ff2211c1a88a49277e3662524c45908ce11bc73191f31cd9285e2b38565004a230e95183848c4b4d9c734820d1cce1de419986251cca187c52d80088c4b4da471845cf9be60c9418d83131afa06c40d088c31cde173c1588e17053e29249e945cf918639bc6f98d7d03420c9418981b1041a399c68687790ee60c6c08685cf0c2a39a431287171cd648043298dc3032a160c0c08a168b9f230c1068325062606c49b385ce918735f46f987750ee62a84157865d26621a8c385823309f217247318e69065e230a550cc4f1c2e37cc6be81a1064a0c4c0d883210aee17247348aa104be09745788e4b279e4f5a627ce171afa00cc6f981a1064a0c4c0d887790ee60c8430a8e69154208cc12f92ad052a3472550c7770ee62a8497c8e6c95431de41218c511542180462a4c2f985e34523dcc7b906c931263be811c985f1ddc3ba8d170baa30ba623d347007d3096106932c983b30145e5d20d03d52f1e01b91fe974b0cb42b64b99875201025b4d21d023d2d6e10693851cf92cce01980528c4b2d943bc87750c4a31aa47fc0df032e018247ccb550ba62d9246ac1fd08561a32461d239245921063ba877327a920c623493c08f6313dc1d2414d829a0152390c8f918b119be1df83a28c13175c2ea8cd28b47111c21243ab864a0c4c0db83ab034e4f421d5c3a9034e050206dc5992386168c30480db07560ea41eb87790ee618641928313036113461f08841265d0eae3b987790c26172430c819702fa3834192832106360c4c1d593e124f50f5e198820d0ace1594192831b06860e2c035803f268a06520bec03723a6485c8eb8d1f02ed036e2b3866f0c12168c0be91c3028616643bc87770eea1594268838b06860ea441888d51a9a313c1eb83e107ba230c47f8d090baa1c84612803917322da448387b1251e036a47fc5990ace15941c583430752313c19887750d7a3a5447f8ad1001123fe3bb87730e2e4cac93c865523ba2cca461c7790eee1dd43b48b551a0a340c38b87210d7a1b0c8538746906308343bc87751a36395468288ff19f113461068779064a0c4c4188d1b1caa230c6bd81b707ce1342461c32506262f1a418c3250626230c41891de91870f7c8e98da311864bd247fc717276a36a4995483187c23122337c5a3106219bc2cc85670aca23fc1c585a3106200dc72b860902fa1de43ba83a916b63a4430f83df1a4617644618d5525e92d6e01b8e572386474c93c91d710b247743c98d8700d600fc0bc8cfe91ff20c430485a321c619be72b91c30cdd235630f83df19f119be01b87790ee6474c6e891d710b20f7c7488b5b0c26172474e46098b4605f441881431c86159c2af820d07aa15942cc83832386182433780370eea1dcc8e98b9d23ae13340ba82951a3e1a8c724466f8ef21dd46304609841a1de43bb8775064a0c6c6798cf719ea311c333859d183a19bc646417d979608348e181430eee1dcc3048e1d11aa116447f8d430d62195435b8e8f046605f247fc445084a15fc46e460991aa116447f865f0c1123fe1068cbb1a85235610694231ca520c62d1820d174a394c661936f1062235410687770ee611649c48d4291ab08349b78e750eee1dd49cf83a9067223fc34484d50c9e3a3a418cba519864dbc8e192eb0856083473a88d51c3a32ec41848d5841a39d446a88318ada350c4184cc3974a2f2e1068e3c974b050c2cc820d0ef21dd42b385650abe2e945e5936f07aa0e0c6238c618bae17646824c478ef21dd467985d519ed2f2e3bb87750286168c5e586890856470c3b98c470d6211649a78cbb18c223541a88e4c98c30d4470a4c478286168c5d28bcb0eee1dd4344842b0302470c62392011b8237646e384652749311e5e5842b238616643bc87750ace15946238cc30c3e31846918cf90bb20e0c19c8d0e998739dc9e593a498c306041ef935b1b81311e01b91c30ef21dcc2af855706360c4c30c9251032e172427e82b123a615b48eb8859248605dc6238d1f16b6316e2eb8ce4988f39ec9e684189797470c3bc877306360c4c2bb864d0c9e194432982b124f24774309855f0aae13f42cc820d1ca22f2c30f83df1b1a335c9e64bcb8aae159424a8c46974b168c01b91c302861de43b985650abe155c18d8313179615dc326864f0ca2194c24a84fd0562474c8eb8173032e18545d28c47a796338474b4bcb8b46470c68085a3006e470c0a18ba51c821ddc3ba9334974b16642b3856523a6475c0b9819711860e2c63048c3832e47c4467466f974a2f2a2d1c143238608347338e4b118639b43bb8775064a0c6c93c8c0523ba22844578cc31cd2) (q (ReplayFast.packedGroup 6 0x6040ca84450abe201474f8cbb1c4e08c4601455f8ef21dd42b08c2d186216743338118884334341a143ab9c920efc06d41b797ea0c6c192820d0842065436081431cba0cac2b69243115a207468681b71896389a0dbce7b0eee1dcc2b28557075606dc2e784951d3e30ec34c8c3c8843050c72e832b0ada490c456881d2402389c724936f1cf60eac0db93dd0b9d0eae73d81b72799050e0a188591d0d050e06d83ab0b963a5c0a18421188e3a7435e8e9f10a62ea473d8e0d04663192210c143041a3a3c06d83ab0b963a5c30f8b550aee34343bc87770eea389c2108e9f0d7a1a5c34c8e9d0d1607f460e832f16522a5c5b58e7a8287083474780db0756172c0a144219c4e0eac2bb87770ee6214c3598e7b04660cbc0db88ad1d3a20745d181ea875708347478d0d064a0c8418d831324a23a5c30f83ab1c4e10844298e7b065e06dc45691d30ada49e474e881d1156490c450856703fa081c2af8ddb0b4a04dc09445679c4e214c73d80db0eee1dcc0f582330d6e116420e84cd074d157e74e820d1d1e1de43ba85650abe0c94190831b0626199c33482070bba176c6938ddb2786115a210c3ab1c4e083474792511d2e187c5aa8e9f0842159c34b869917ea39ec19788ad0ada207492185cf8eee1dd420c88d503d5159e1068e8f24a2050e74b861f0ef21ddc5a4814288433a7c1d5820d1d1e036c9288e970c3e0cd468687790eee3a7435e8b470b0631a433043ab841a3a3c06d92511d2e187c19a8d0d021a160c32986590cbe3a7474f8e7b0d7a0cbc0a1d27911421e1206dc8cf0756050c06d85670abe083421083d526d23a1c1d485cf065a1de43b9803714921b04456870d0f2233c474b442181b60d5406d83ab02862bc47249369119e3a1c68687451ad2173c1968325064237740b48c4f08421df46ff44218ef21dd42104af18756050c72492d10756050c06d88cf26d23a1c2e7832d0ef21dcc9a488b90bbe187c74b88ad0f2233ea2b0c7790eee30ba210c5d90bae2fc21d5c20d064a0c6c1d585610216065402043ab81b6159c2af820d07aa4da457888cf0ef21dd4192832124a60eac2108b5b0216058401d8d51141228042ea89dc8757036c2e788cf07564c4498d8493033a36221d5c0db0b9e233c1d593112636124c0ce8e9498ab14dc174930a98a30ba43a643ab87ce0eaa627ce871ad2052c6ee4c479a1a312a5facd0d24252bc606d83330eee1dd43b9832106262bc4004810d0afe097454d86b317e9309693c88a108c52fe6965874c979315ec2bf8baf8e12032c3854ba180d600aa578c8cf01b60ccc3bc87770ee60c84189800915e204342bf825d0d662fd450d85d515292e764818b9b8faa4dca578c0db06660834578800896b7159c2af820d07aa4a8c578c10b268d23e63cc87d2919f083447c81431d1e173c4678e75006e083492987750ee64cb427c8af10d463874700829525592bc63ba877309f20abc35148cf8b9e083401b81431d1e0cb45ad8af1119d2d6e106814324a63a3a578d12301b529261aa80da91f3050c1068e8f01b6173c19687770ee6214c92986551cea1ac422c8037119f30945cd48599a1a1de43bb88590b71230e3188867919a23aa0a1cd0d0ef21ddc0a185b901b621661b98d44909b187c9ed45fd828e04c20dbcd0d0eee1dd43268c5e82fb3434a16414382fa050c26681b70ac34b8c06d41b78dca0c94190831b0626042c08682b102c22f120a1c6e501b61de42af8557028613f44299311263606dc46e810d0af621345b5925117ea390465c8a44836f050c37280db036e4c4465583a91a1a0d1a0a1c5cf006e0cb48fd85fd0b9e08340a185611cea173c06d832d0ada490c5d793108ac300dc1968859173a0a5462d414382fa1b942fe8d0d028615845e28c570aca159c1c68025041a157c1ea9287041a311a2fecd0d036e0ea490585fc8ac30c6c1898561056117f62e780db065a343410683a90bfa23e473a83470ada10ac9219123082d17f606d8d0d07524e0c2fe817d0b9e0c941908867052a059c5e24867865a474c43392890de117f62e78037065a17f442cc4d323a517f63ba86e9167e4a8a269d28923ae05d42ec86f082fb173c01b86e501b634341068e7d262211640be8e3b0bfa0ea447c8347085632ac2228e7310b2105c43a91d72512134a2fec17d036f310c2e7417d81b606dc10685cf0eea159c2af839109aa39cc429817d07aa17f43738ae911b905f61068e7d0dca0cb43bc877326de3a0438b8b6524e239fc30c819702f906de1068e7d0b9e00dc372877506360c4c0db8c4d073a23e426a8d1f0dce39cc46e810d05622ada269c20d1cfa1b9418d83130de205d438b8b5b0baa3a042698ce490b3173c73984d50abe1b942ab84fd01b60ccc3ba86e9167e00220dbc85923de173a06dcd0d01b6230c0db88cf02162922461c1b71186233a0dbcaf10b9e1de43b98325062606c430c81b6919f0c6c192820d032a34343bc87770ace157c19088cf0b7616e40af837d07aa0d6250bc631271e019a467c8cf06360c9410681951a1a036c3bc877316b6285c30c8dce942f343406d820d1cfa173c50b8d192381285e5fc8140919f0c9418981b30ef21dcc8f28612836f06dc5d08325062606c4686820d0ef21dd4467925918ce31ac72985d5142d2e862e78df1279236120dbc3250626) (ReplayFast.packedGroup 6 0x21d40f6924703fa33e6215808699ef150c3b14cf5866a31a427b8577085133ce2bb856f0d120a2c3484cf183f209fc0fd4cef8b9a3362447c2eb0256223c9ac4ced886e21e2675c487262133962e583a685570aac12b81fa99c3147c39a4cd7865e48d2669c36b0b1216f2668c1090079333e3a88612998f07f414a81ec86bb042c08483190646318c1ae4cc388ce09049184cbb86b604dc2df4cb9a4ae0d3a655c109020a016a3e5c0010f9607b2646c7171a7d322629b82e901c931ee163872498d706440954c67805e00a425c840d040131960ef81d300b931860e784030c61317e17c85430c221d9a24fc27d096a02c49b280668937127c2a9849a98bb0cdc1998c5b8972125262cc04705ca039a62bc331066615542a9838298a7150c07c4c4f865a44ba625c4bf096e4a420c7c18f031205f2623c187031a05f261fc2f70a7e30ee357876698630b447f54c2f8c960d5a616c72b0e1530662e583a2982f12ec36d4c0388ce10625f8cbf117f72fec1f383e9220d2fee88c83e1221d2fd628c873a97e33df47b983df1ee92f1629d87050ec52ece17b87629753184c5d1c61b03ae4bf25b5c3572622235629c88d496cb0a0c12e4b5b82560a1c0934b55844605560aa81289653102c3244af18a36080255cc127059e04a255bc6b30d7212ec3714ab3850e0212402c6bd100a16a2553c4d5117d2926241842891eb13d48fc48d589720832467c3e7073922fe1ce88b5a5321072447c2811081216617a80a110a7150407c484d8a86186a420c1d9059605f241ec033000d20ce32f84248ff70cac3fd480f8bea17dc168851f0e71201642388b48f9f102c32247858ea21ac23bec32d17f51de632e81f68eef09046b047758d5a203a360c5d50d811dce25d86e08ed30a3c41e474585ae09ac41947218a261764386d37327021c9a374c2770cce1b1a360c1c90c5d1ade29f82f70d5e1d8a33ac3bd1ba5198616985f10e7518ae0a385a918f604ca307c493262118263e780ae8bbb132437145cf8cea0b442c185c90e7516961bc85be8ad715cc2dd45678aea16ea2b2c6350abe158617d86128abf18d430b45578a2e146c2134421808200f40ed807c87af156c22083ab810e020c144929c847718d42fb40db81b608ea193c0db0c550c9606d93548643036ca14431b81b64fc2189c0db267d083606d93a8840b036c447420181b615aa0bec0db064d05c619a934481b705c406d412f89f60e9a06dc0db025e1734420412f825e05c606d857f255504be06d87790ee604bc2e58bb30c2904be0be812e82874a9c0b8412f841a04bc7448143064a0c6c1898e1d05620a7c0d98720836f22fc307412f82fa04bc0a180db066a343410687750ee60c9418d8313056206dc10085830216065450e8a3f0dd228e2100c143025e0c6c18982b101b634343bc87770eea172c70f829f04021c5c748868b03fa08145599210840b04bc06d85cb0286080438b8e911c3e0a7c18d8313056206dc3b985d3040a306c60a86e7073e305a102c7771a1a1dd434581fd025e036c2e58143053e08343bc83250636065409085bb1cfe2f140f6839f241a2a9c6024201825e036c2e581431c3e0a7c18d8313056206dc1068775064a2ae460c81951cf21dd40a1829f18321ddc6778ab90ef233b45b280db0b9635346868769099a14a41908cd30a060ff41d58bc50c5222b409087910d1632240b88e910402081417386c311210eae3ba877919da2d9406d85cb1a9a34343bb8e7f0b7604849398e070d16322462e81991d22080410282e725190c863ba8ab9075234fa0dbc0db0ef21dd40db85cb1c3e0a7c1908ced0c120efc720432181b61de42ea85d916aa333c373839f19c906de06d83351a1a1de43b9858302162ecc30a91e2825f050c06d83351a1a08343bc8775064a0c6c189812f1a3e06dc2c1810b021a06541588a1d1562175455b41b78af606da097c12f02fb04340db412f82860c8438b8b650e820c6c18982b101b61ddc3ba877307560a7c71286b10d6611640be861f0c06386c097832f168213dc70c412f9a1a1de43bb85bb026e050c14f8233115a49940978de082fb050c38b80db066a34343bc877519ca2d345a584f70ada160c70c9243073e105c0be8e1287571c5c3ba8ab923a90c8618d83130562050c68687770eea1dcc1d586b107ae1a2c0fe83211c4a0a7c2af921086431dcc3bb86b10bfe0c94190831304be06cc62943ab86360c4c1588d0d0eee1dd41d583d70d1607f40a18557053e157c21045578aca155c7128e13109a4dbc70d93690929157e3b9832f157a1d046974421828623d44568e25103a07b21ebc31b06260ac40a187731d364ccc3a08abd11e90eae3bb87730d660c6c18982b10642097405080cc836f4aac06d41439a1a1de43bb81431cba0cac4569265036e3a1c2dd81371c1a1de43b981310346065c61f41b79c92050c72e832b041a3a3c93c88a123a622ac06d8d0d064a0c8418d8313075610841ad855f1bb606dc1eb861f1d2e172c92843d78b4e4a9c2ef41b7864a0c8418d83130abe376c2cc81431cba0cac1068e8f036e3a744568e490756301445787911a1a4bec1eb8d8b006605cc0cb81a726ce3a5a2afc3ab1c9234340a18e5d0656083474781b71d3a22b43f78421068e10ac1ad92791142301445787790eea0c94190831b021e))) (q (ReplayFast.packedGroup 6 0x480639592011a01496e3958690a4b313043705255a4861c62683cd070ad9494e0d38176a4a304f49c5524d82f200fa843c241053e421a91ec4d5053e1b12442c88508e548e614f8c7ca46f0a7c01991f2a46b076c716523380d63b22918d3130d8d48be29f8764a453090412290dca417193490552258e9e039c3cec79d1225484e2e692baa4171b343474d8f8346363a904c6cd0d6135463478d510d15480e1b78646a3f748e48fd52018e1247fe1788766a3f7090460e8c75026547e6348868905161dca871c5cd21c5369e2e58da6a3cb04fc8f251f3a4d249ba8f7c26d1a7547b60d3814c90a31b2442883648bbf49fc2ef43d387960f4a8f5c18102e52e8e0bc8ba299ff33fc23151e58f1a06a28f1c54100b5477e1888194a38748e49f951c1806a34828dfc4fb074939e601992671cf14576169870aa2b3104c0ce512380d600f2871c3a709de38f2861c1b10c2d429e17981b0885b1af4234842ca11f32ac6d3508b8342496a843c1a324b5412612283c4a087445c2c291149fd7078c0f0802c9d2f0f84a1b8eea872b119c1958d210ada211c9218e4b072a10725d1c3a906b1192e6678ba30c7e192a72ece5d0b163a5a441cc530e251a4e34988829dbb0a7c0bb4e9f8ea21c4a74ec4b9005d1fc609f87f119a93a467488726905f20bc4814e9b83ba4bf274bce5d0b22165c8ac4e959ea6165c7c44e759cea422a482d33912091ffe195856c829f21740a787ff11a53a4647d8e8f91161372550caa1244a39aa746d21d02313a2e84781329d1312fc2618ba09d0f4a5c1a74e8583424c72740c8990b5139fe1958d209cfb04f473dd33b023939e64048d1a8f531ea402a4e6b827e39aa73bd22f083939d62cb915c9ce701ac0144e6fa72a392a736c137269539ae12081329cd3090c9f24e6788fe1e1272ac4671caa391a732d043028e4092731c1d90329397672e85890b1e421a72ed0550b0a415a72cc42b19ad2fde1228bf69caf0b4c39d4e55a49a1072729c37b068139460ea817c9c9b065c8f84ba38ade1d445d18cce9c97119c1a94e498e2a1c22723c46706a1390e2a8855b092d0f4e1e982009c4b38940414e419a9a169a71ecd85074538ee2ae851b084138e60ee81e3007d38c601d9343008138b616781949c4f0a2c3714e25851212f494e4e23821200ea710c2cf1c020c5c16793569c3f0b241184e1d8512020a455c7170de1178608f85e111561fa270dc5711bc1386612c93309c2f48bc20c4e15879601e401f4e1387a60102706c3d50841382e17d86b29c0f0f540204e018082102401d4dfd85d605f26c2c3b91b0936e62b88db89bef0c3c07c4df585ee186a6f9c7510e1137c61ef8fa297970be407c47eb823a2f2c3f54de985f61d926f1c5190e69204e0c9818b02f919c640986709bc31d443594ddd851e1b8a6edc1a319a936e621d8db89bb311d49484dd788ca35b26e7c4571b8f130c0404dc1827e37026e1c0c1005d3706125813321be31b26dcc475084936a629d86129b4f0e9c5b583a29b4b0ee41d144f589ea0e9a6d1d04903ed1e6e3a8879a9b330dcc9484aa1840e2a826b4cd691159364e01b8d209b1b08cc22c8d609b17135466b4d89853e060468487ca9b0f133466b4d85878608026bfd29d019212f49484d7d83ae06c26bdc3a9074935c65038d708f2700d43c94d1f8202347a6b6c32f274923a63b588e88c67040c319414d806605322e7c5cf1151315607e8c5498df1444637478f85ae1e3a69dc1031a75153e1fa854e911f16544474745856a1d12192c0d1064935360e78d4c904b070c412470785961c1a6b4c32b000d359e2e492ba8e430b1439045a58b1216926b2c76d26810ebe1f983ae9a8f19f46a34d3d896a34f269ac4031a6931ee2898c7a9ac7164c22a92ea82cb197c214416382ca0c740b14ccf8b92333a676c37919d9340e2e38d028abf170c2af45658b8615926b0c65525291e1632a878498d30cdc63448938a26224a6a1c5911a85343e2608d0e98d716446354cf785fa33da629c2fd18a5313e1958c4e8ed313143b445dd852217723bac4bb0ee92f161788bc48cc3147c3304d578cbe07ea6aac5970685354e32f81f89aa30b4c28e873a9a9f0c4418e825c9a9b100c032938f1a69352e32c825903ed3526329868e9a8f0b4414587390ab61b8a6a2c1d103611bfe16686ff0e71350e0c881269a83070c318478f856a09ac3c748258c0a18c23e1cf971f620f7c7d0424d8162093441287c28e0f1c1c1584d3d84fa1b2269dc2b7038e4fb269cc5e70b0518ce0e784030c6531e62e18c789a6f170c31a86149a6b073c31743c58e821a9a082c5c7078a0e92068c10501a11f3644587cc91f323e40344d338a0a1bac26e4d2f8b0e1b342dc4ce78b0e1b342dd48b5916a0e6a5cdc46519cd03663ea80d88d072e6c18545cf8d06173a628c53718a134ae3e480ae9a4f119c20e4d238f321e3a68fc08d04de37b4073482b8a2e20aa68ec2a303f1346e01993fe9a3314e424b4d179a2e358c09f8d529a2f04f40a58df69a2b069c3064d139c46081c6eb454f894a14b42a74d11805e01f2687c28b0d021b8a227c4c308ad1126224844f04011f2e0c087cb02e9342e0ba8d09a48a047a63cc64d18f1341632a85c50e2505360a681769a070edc3d84d018b8a193c395871099ff22843f34cfb902e) (q (ReplayFast.packedGroup 6 0x77c0b08287275951267748f2d04863be2a23c27b0b3a1b22a22c4c10111510e0e78066a88311149b8543f89f236caa1ec0e90149059629e854102c949de09a927701313cae7958ed7040e3be274fc6550b923a7aa1dc44326e149269248174864316241a183c9064150e625b849492b313543be48b192b2258c4588ab492b350e44ac816b116228d2a1cc95d1162297a478c081010607f421588f0954f00d41f08aa6a6e34dc421252578262495c1a954358816333a272c4e504014ebe164817c81a303449d7537181a24dc2728c0d11ca12bc60688af088a30344228507581a241d29d2c0d127494e7e068939e9bfb03446fe540b81a2502a1e9c0d107a5438e06890e29b0b03446c24e3d81a238f2409c0d110251126068844896d703445b54c4781a2311a0c7c0d1031d319e0688c6691ab034446a488f81a2223a420c0d11081036e06880da86430344190431b81a20c6a189c0d106250836068820c840b0344102420181a208020bec0d102f950ce1de8676a863135445a53b984b24ee2a17d2c102d150b62c792eaa65f0f84997532589aa0e6a601d1fd1bcd0d762158c0281a303441ae92aa97df06845f78d1aa5930cbc69051f7a3ee07ea962c58d25894a8623393249c5f11a49924b6996d22152715c58d17d5388e32a86b49b6b04fc08c4da386561e363c681309aeb060469f431f863e49ba068c0d11c45356e005813d23cd34ae25a8cd184fa1b1c655cd2b11d9106e0d0927a86e713f40674121826e04846d1432387522f1a18fd1c727e50a5e26680ce81a303440c880d125920a5a18cc3332541042620d8172820f0f841a740d199a20c8c18c819507a20ea40688d5b1c5e0c7c0848323020e00ac014835b02c20dcc71584d1195635d2068c323063206541e88db5001605e41d48319064606541e88e2f065a00dc003926710be20240684df38caa37caa15c1a1026103469028175099a0a54068542983460f7c0a054258172113404144518896114410054218cb207daa0cc1d902cd37e63298df8a62f130498b540b8b16502a6a4c21f0b2a3522a05ce09108204aaa02c7370e7a138428e93d2a7ff12f42618424a7e312ec71352cf9ec23da41ef8f5e98f3192463c92fca0eb12dc28e82009cb714cc3b581cf0c024b3a4d8c6b50ec5259637d8cf68f7312c400d85a10f72019a152c2a520e9254e1c885031072248e44684dc81f7259417a89530506026c4af80fb020603fc035892300110d961a5836492ff0d2c1f7485983aa186207dc0fb01fe254c4b2828305ea026c42c895f133e002207dc0fb12cb03f407f897d12fe002207dc4592622254c14180ff01f6040c17a809b12be03e4629853d01a600244d889231346265c0118077132205f4189834b059a396c37389aa92a703fc080895112a600224adc96312b3256c4ac800892bf043412e495992b205ac4ae495b92b605ac4af496392c625940044e5185e63942738c597024d26fe4de89bf0011393e3b286b09b37393c6cd84671ce105460a88126a75f194c10f93aea7d70bd493f53d585064f526afc2831abd4fa617280e49bfb09fc6fe53e18b8618e440753dd904647148ee84650486502c773425184a2084c0fb45df8bbe05ca9edc587088e4ea43288425241614e49cc849c9cd3119473453d78ca607e29eac4bd1abd4f4e32f8426a7a3087c2ca8124a79f096435c53cd8bda098a99ed33d01314f2e14480a2a79312e41ab53c3819a0bd40fd53b7856a4eda9dec65f03ed4eee2078648a77319640fd53b784e64fba9dac0b501494ebe44781f8a753194421353a585e6075c0be53a3898a1b6a99bc585266d37ce2e48df2a73f145425b853904014dc69b892eaa7334c5c34753958b7e4e4e2dc81e125cd1b6636c84c9014e02949c4c2f504bd4e1615882ef019d4dee29f8712a6e30d1c46a8426a6df15d4143828b0b7d4db65368a71069629d2578d2eb068612dc5785369819a14f40695367877e0d0a9b2c1a1034e436a9b1ca5b142617545304da7866a369c1ae8008a6b308bc9ac4d1f85c2347a474c52f11d13a5e01a8e96a6bf0cac9335325865e4c92319c7710c6531563b58c54a4270cd490944f58b9a13d297cc58725f120961fb8824a6b7164c7e653578b963692441c88301a94d563bf91c527e54d461448230a69701542669069852a41a299fc097267e07aa9a3c4f1074d488e0959223024d4d0e0f08c2ea6831cac384528784824a1a99fc1fd0156021299ec8e510e6107299dc1591c11183630684aca58b1cac962533984864fca99bc6350b710aee93282ba895b47748e2834f095a04c28dfc5cd237d4cd62e6812ea667090493c8d21241e47140b78134841f083c05952218346050a70bc4651c2e48820a1d32d03fa07b440a8817238a475c0a18130a65b04a4095813702f24ebc098532b896e1ad2994c40726154c7e29f8de8a63b0d6c723530f8b7e4c2e0f086468833119420c52fb8b964dfa97cc64d0d9a1a2297ac5c70b96191a92fc46709aa0f7c92f52ed87be472a396c72b0be51a8e39686a2a5b3064492e52c3a1be0f1294cc1df00f94a5e29f87608f4b1d043d252598c6a16f20aac68b02aa4962256c13709594a560d08faaa50f31ac6a1922383fa04dc911527f8502097a939c2fd0ecd49c601792698056077c0b0460d8c3a1832916c78d2459) (ReplayFast.packedGroup 6 0xb6c42b885f0ed61d3c0dc87a7238a1e444898a8900a604c48f78d1a958f15fc5638fad09da10a2563c10d1efe47cc0da85ff158e14f46fa81b91e8a09042338a8e958f042c7ac91f31f7a2bdc591834b08ce2b1c6838f449f7b4c140da857f0af613547de92338eae1c4c18981d70c2547ce2bf857b021a47cc0d081a31efe3ee430d884d0eae14fc29d8df51f7a10a47a2829f1f5a135466151f38afe15ec52783e107be3ee430d87570a7e14ec7de842914b213547d650d981720802869c57b20fb043405283630152186c1418fa985ee097a7a8c24115113ade547834b150937560e981b09ad31be42f94d07865a0d6c1f083df1a0e03b46ea8df49a0f0f7c1f080370692104c19680d90af6316c6fa80e91f723e3c6b4820108160ddc30b8d071d6d35a61bd8eb7001635a26fac57b021a029405483630506018412f8df51f710d8e08680a506c602a2683c1971b451346196835b01b215d401b8f511a0e402c8008fa9068e0ea42688f45204a10140788200a04b3f840858fcf00c2016c0cb8da324653ea6196810b1f9e04347f88fa92026400421584552042486c22e8cd69f53341c19680371ea2036481282011f5241162bf84250a72109a812c57f0aaa12742128fa9888a4002683c32d006e042c7e7900106da341a7a8c10b1f9e40041bd8d079a0e3b226d1c13d0016368a748c5b702c5369620a8e3725ad2c662bd8da494fb2d5c58c866914f92cfe2ba8405080e16e259dc0c30105268608581630aea131c14693929327042c1c38ecf02161f544c1c147204d1f565008a050b3627aa3e9c1d925cd1c3657f834b15990f0e08680f1019e018406684f305da0e3616682b081b30e3428d83c301b201021d8cabb0c0e291a06cc38d0a3a146c28a80d909fe1ab416589630ba21b9438683b1132a26a44c983910a4e0b0474843b18e1a0e3428e851b01b213fc15f93730fa61f54432890311262ba4582839107e60ec2386c38d0a3a145406c84ff167e2684160870c84eb042c59d40d993060364043851501a603644c4851b0a2a15d42bd8f510ba209d42fd4f518a363c6e02086ad82160b2c01e81db032909d616586ac816709d40594ed1851a0202759c3d30be53876169810b0bd62cee0ee8194930714741c646ad8d5a258e086938487870f0c1c648958a4e0fb61f9839107d922060e881b28f2f0b2c06946ad81b229f416384ff0dca1c321e1c51501a50e3604380d98ab615443cb83d3071a15fc3cb85570af6220444a882b05921ab44b185750d120a2c28b870905e205f44c180d903022cec197810d052a198c0fe83c3007601b40ef80771c3a044c75990a321a607b401b8ed09d670cbc09e8f1b1d6600dc8f94e1d941235944c04b3ba1b200ec03681d503be01dc7d48f211333068409e89e093071e5c2bd8881112a20ac164857f0d5a258c2ba86890516145c38482f102fa155c1c6855b0aa2042c4c1899907a600ec036907d03c6075459d8f50933326644c187970af6220444a882b059215fc35689630aea1a2414585170e120bc40be838d0ab61544086810b07a600ec036904503c607547a48b3b83424d8a4ccc32f03fa1e5c2bd8881112a512c41549838f2e15ec440889510560a542bf855703fa0434085902d204a0cbc90848958f2e145c45280d281b31e5c28b88810cc61ab41c68a39112a03624b8d38118f5229608686ea912b0e343568a3913060b1c440866309fe1b945ce8c7a81b3043406c8a1d0dd70b249c240d99456260c3758c7b01b2240a440c10d0216258c041828904620b243cb88638a2e034a3cbc38d00811ab64b1810d02160b443568e1d0461148601392e6871b14841c686ad8a3e1ccc91a452192c604340858e1d25710e364b1838d099a14842ad855102161ab41e98e2c8d5b1ab4167838d0cc60c440ed8797021a25249ba87d5120631ec37286eb056224c23cbc10d059e0e3421a86ad03b6074418884cd0cc61e5c9ba87d51206515c63d47978aea258c97f8a61169615ec30b8b0500ba012c3028f8c8d5b156c2a883d3086a26944d4876d12c6266408582cf0afe15d4344828b01060e3426684270cc6156c2a884ff1c5a00e418881d103b22484a2789810206100c3cb899d0d5a339c24c809d019d1ab64c389210ab615fc2bd86e10d5a1aa44ca805d13161c24025812d1edd10d608581dd0bda38b21c6c863071a145c4d0438d8afe258c2ba86890cc613fc2bd8347246a00f40418999132617442f9838d086a263a431c57f12c615d4344866309fe15ec0418895167e2c6428b88a515d248d401e85d10be60e3456884358956227c21a888110c50e362ae855b004616c41c64895859e04340858d6526ea17443ea8e2d120648d41888c7b0a2e515a3cbc525082a128c3cb889492c725c4229896292e3146c2e8923492c7042c086807f0a2a147428d857b0aea51342fd82cf25720c3c1459451167651544b8897726ea1f5448188930dca1bac15889629677043459d8b5726ea1f5448188930dca1bac1588ab4a8ab03fc3b784b528b22ba459f94550dca254c5825455821a5152a2cc10d26ea1f54481889328af1b94a2ac2b101a5514e09e89e8a8a326844d4899312a2269c3b68101096a513c4ca89538a4e0fcc4a9544f821a1b9437582b11319513628d9235821600f491a8040a8970a5490853ad8056)))) (q (q (ReplayFast.packedGroup 6 0x429a471c22127ae07dc14a8233063d1f063e088e2aa270baca88c2f50199543ea43950d85f20332a85c22902f95426000829f04cd541e1c4807d2a0b10242fb5263a4c60d4aa81cf8b1f1e3e148ac8f868f27211c8fe8792919f00d4467550181d2540418980ccaa0306b4036805890530ad40f3874510520a82a7fc1c5057a0c2aa7ec26f012202baa7dc2ed108137f61648dfca9f31be496e54f7898a1b7a901c5bf240616eaa7ac32f0efd4cfe93a920d267d53ce175812b02520a04420532b89824caaa78c3d1107553be18683170361494e0199252a9db195c213842509be11dc100530383a64c0c0af54eb84fe097c1868230a9d3090c96354e7845e497432686610d2153961ab931106d2123c10054e3851a059aa70d18904a61ad2a6fc0b529b553761bf802aa9b700bc014840d07055366067949501a52e9618b831d0461202e1ef880b1749535e2ee86b4a30f418c1039186a9ab0a7c26954d380de00f2a68c48709164012a67c44727e953362b78c68a99712f404154c980e6016aa63c1f919e2036aa4dc52f29355236297948ca98b026c07c48f983c20a040be46098a1a18249b940dd91f20372a61c7510b921852a60c023019125fe1fa897ea97f1dac15a86ed1dc9489629b804f0c0e4892941c28d02bd11ae1fb846a87df0fdc302882525060fbaa5ec2fb0ec552e621e94b9068d36566448d9518c152ee1888762a97315c4a0154b78ae2109a211c4230ae20d1aa5ac3a5296715bc1a354b185d62102a57c2cd02f94e3e19b83311b9f373c0434df9866e0cd429d84fc920331849c7890081a303446fc54ad8ae616f42dc81d3051e05f22d1c6510b4552ae29983f5113952a607f85130ad2224a594c1e10b6a2ca2a53c4ab25a91f462d887d090b3078c42c54a586f221e2a51c2770d95528633d86e2a7ef073c2cd928c89b71b9426d488b862e0c343b287310c8d179e29493f68b5716ac2f392fc89b7222c26d549fa6220e12a4ec2db01c9526e34b874aa93319ec36f4b978ade2e5aa4bc29109924a72a4ac2ef01f1524e28d9491880a0802a47c4c905221b7aa46c69d0e950ff61fe862e92ff14b44bf548b820212d444e54438d52509a480c403288520be480872489af1414392882f09ad292632b8a48a9131b8c0b1816703b249727b1d3651ec5521e164948585da05f2a41c4d5242d5206906924111ee07b4923866b0de1513e31a92f2a69f12049884cff829633fc93646c587be068c362528586564d3c77351c9806e47225fbcbf7250949662c292588de71bcc0bb873f032e4e6aa25c69d14a9473ea25944f123d3bfea2a8ecc922b05dc48a91ce9d9315ec3ae86129d7f043477f8ebf1d9151fe0e681c514612bde5278afb0c062c2a53bc57b074e043457b8a7717e151f602792cea8f7028c2a080a6a8f303c402d4eff821a51541258efea8ef0e2ca3ac48d26214c9e29d9326a8e724443f08c88a8e318440d94fc184863f0250bc31d061e4c140d980450bfe285aa37c029081a00baa36c5750c7616f2a35c95d002e24aaa34d0e1029640caa33c57b0c76185aa32c57b0c76184aa31c927005227cc4ab89e7014626cc02d808d00923a82a30c24328bf3f942328fe8a8bb090c7ee545b9fe23f3c1039020a8b3249ca2bc01913d5515612282411ddd3aee0858ebb1d89428608590a128923aee75d813f1d794286086810b1cca42847df8fd982963f62850c13d2141514655f840d126d42860a3824321193996732813d02964282a27c01b12cd2abe1d4924c94ef2a4c53b81e7155d3b36086810b1d9951260869448a5e304fc7714ecda5e23b32a26c9f313d60d2c4fb544b802e007449953938a7e1c22978c10d25e14e0687d835f21e94bc6770813f1df13f362ba8fcca4ff27840888a12a467279c00e8a84a3e7150424a51ef93ce02444fb408f811e2a3c04689ca811f023c04889baa32f263c4ce834b13294626145829101013f4e7e98fe108ca3f5a869c5410146126a5f0cbe10a122f627d4c10d05023ea2812c10d24fd1e76071879d0e953ef63b881cd27dd3eb6298853716613d6617581a49b47119c8db4d0781ee03c4563931101ee00dc03083631a0e043456380f700c20d8c0dc81971b4601142918037048226ec95682db052a0a7c07287e112221d2c54f8f518a7603526d1cac7262203dc01b810d0216412c8888f5101e2016c6d1806b1dfd3d462bd810d032e068c030884d2251341e812900a958f15043a7c539019d03de2bd80f70a72150429f874f158e06d23a7c0f70a7e1d3c2bd810d0c363d447ce8f7f1f720d5c24781a31a0d3d462bd80f70a7e186c3a7810d0342293c1f3919322520d5c2478d0789a206e452cc241148903de3a7857f0af64c447ce81a101ee293c1f391930c361d5c29d91970852296426a918881ef1d3c9888f9d03420434888857b036a03dc0dc900b0482341c29d853d0c26075c97881b09a0f043488880370afe15ec2148a93231213549569197052a1d5c389474fa3e61d3c0da857b0a72150429f8ac78c26075c0d882ed01a91d3e8f981b50bfe4c142bf857b158e0f84579874f08522bdc68384d508ce03dc919902281ef06d42bd90d30a8603dc6facd7d0c25341e68380ed21a5341e086912103723d44809474f87c2065c2918037021a133429d853d0d8a0e745858363138a) (q (ReplayFast.packedGroup 6 0x8aa3adc06100b60754a434757866e0ccc24d84bb1a321aa49a0422ba58a17142c6872b0bea101c32786890eae08ac97c86350dae480428b820084571634395864f0d12496c145822b0c9e16343958689258a17142fa840717560ccc1988bb7176a1d6a115d2c50b8a163439585f5080e193c33981e1045619240be875917730c4c3854bb7898a0e0a5dac02f09920f4a3adc58d0e56193c344949701051d5e96285c50b1a1cac2fa84070c9e1a2492d828b0eae190c279875a8eaf154c3ab86b90dc11d6e9a08d010eb64eba5d9c46904962a3a418c32f10612eae96285c50b1a1cac2fa84070c9e1a2492d828b0b0603645d593411a020bc4164817d0c8618e43ab82010d9e48023abc5530ead2eae2c6864f0b8a160c06c92c50e5617d42038b930d112e7e86e80f723412e4e2798b91840213240414b8fa01640441f08f44971b0fd4a544b8b8a2e2e262798200970f14342858b9e8ea713cc14593411a020bdc3a981f104bd2e162f592f11e0d2e0e69e84b519552e061ef943723a1086e7128424842b085410d817c96ff088422380848ce3081c338921896fb1aac5d94b7b880e4f325bcc61f06b61f3c5018c2496ef042c0048b7586623f420a7c59f029d2dce9318c7096e300cc8f5483f8016051c1af84671c8e4f9441f824704721e7c90e8899003e37fc08e85a7038e241c15e8d2296df135465b4b6d8e564a2a429c2f910a5260e6b18341285a147c4548086920b243444384728e530d2c7fa40b381662414394467d854e1c2a092c12506620cdc4c1867d010d260e33d851d08ad1bfe28f86fe8eaf1d4c3ab86e1063a1922474c14b25e119f6687867d0bba020a448c76b26190496092810b021a224444fc2d12a7922468c493172942021a37fc5e907a91bf65408a7113721b7452146f5a4fe04444da8a3f14461b7617292248db704442f5467981565164a31467383c20582257c57b17521912059c4af016517ae767898320a91796195904e8bc71dac77245ab89920a44370454d87f61424a53454b8a1212ac44b8865113d14a614294691dd90a1609e813f1e51049609282850caa14a418b831d0a9a1b8c2ad854b0e79153614281250cf21cac6b386448a530a1409285ab1ace1922142c1251a8e0a1432685dd0a520c54a2286e28a5317746a387390a3a0222142c2850a52152e2f18d388a534bf418b8736850b049433c8c790b060c5c0ee81e30bca010a092d53f024a1b8436e855b0ce6160c2f192fd0c8a0c5c2e48e2a824b54fc18e831504d20a44145828f050a4bf432485e30bd217ac2ff8583024a19cc9d186db0ab6128425d84c10e721bfc19f86e50dea196c32e86fd16e614a42a5854d19162eec6488c95193a320c64b8c9b056e0b5c0e283fb0a06149420a8e37112115365b6854d196632d46628cbd11d233025b6cbdd17da2f945e98be911d30fec6d2454d838a04442a68cdd19d2338c20a90528a9b079c6d882088a9704045c48b8116e22e3408881e71b5914a65ba85290a961534474869d1a263a62474c10116da2e0c5c38111082a37122a6c2bd0a5e1dac2a681c511d2179c6538ca119460fec96b45e78ed60b745fc93b68a9b15343a689110bce2dbc281850917c52dbe5ed850117ad179e3b5889d29560fec5ea454d85ba0b8c5de454b8a5e1dac5b7874d1222152c2f38bb9176e140c1fd889c8a9704042a5854d18162de22f3c1c50a5e2dbc3a689130ed64fb415b8b7b003a179a5b7c2dd05c631fa2f3c52f0ed61d3448689130f8e4fb405882b7012231fa294c76b0bce07145bb8c9919262dfc64385290a060fec08082dd056e22422f3c76b17822f645f08b6f17ce0b8c1fd81010bcd2dde15e81c502222ddc6528cbf170a0b742948101297d2dde3b582e316ee337c6668b8b0a52140c1fd810111212dde0f3903a96eb1dac5ba8caf191e2e446648bcf02020714088820896eb1dac2978b75190232145da8b7d05c60adc0e281011dc92dd65ba8bc3177e2f346068bd096eb0af40e2811117262dd46568b77171d2e4e6588b9316ef04044744b758a5e10548418dc50d3a327c16e94be96e72dcc6088c07188230f460d8c3703ce105487c4b7396e6302460f8bfd1842304c6068c2296e71dac5b98b7718662eac6148c391802040400e850907f614a46ce80b296e71dac2978bff07f62dd41fd876b0a12302c5b98c0f02024b5a605c52f0ed60b8c34e8e4526192ffe6138c2b181630545ff8c0d882a1a740f3912096eb30345ba8c3505c61a740808503261954fe33c85ab063a1b72715c7390e7619cc71545e58a3e179439d4bf58e022fd2a9ec28b0cfa08c29bac2e90e9525c64b89374aa7712e425d9336aa7315542b18496aa6f101c1005535879a0f1c10055338b9a0e92a98c3b50401496e327858d24b554be3f9821d29e61de2a96c13f1cf554ae2608d0f1af207da9a0c64f0b8a4d029d4c44327510a9610c82a4aa5310a42139527890210f410040dd838e0372a92c6510b265102a91c56f0aee1a3aa90c40d00b537ce23f8491040120d638a9241241a172432a87511be61c2c2668295106a491aa8fc65f2881547632d9440aa3702d40515519877e15bc1d15517a5d654562b88424949313b452453d9a54615fc9b84bf389860802422c2211a950d4e232884506a62fcc33493d8a7af1724667861b03ae) (ReplayFast.packedGroup 6 0x26d22a4c9a915850b9644f931685b74c5c100416f821a042c96e8549113e46242bf86b90d2a03642bd86e5262205bc3898545074e0b34175895f0116029426482010dba186c03082db0dfa03f47d6879d161629945f882e5009e038c3ec87e111f2283c13988851c3a28fc37a8d6b29fd22161398b0b14ca013c172857b0c36042c1f1888504063d5a47cc57b0c360bac0be81bb021652c447c8a3f07c60af46c18b8b1ead0b6e030857b0c360bac4af808b02fa0e9c988810d0216273c4e589db138a26e429289b705b62fc41738607136652c447c81df136a274449282bd0206012c72d81ff1ead1b7672893a500b6333c0da42db938a276c1f881bb0af6042c30d8061136e0b9c303874b121e1e6446682db124a012c0338f5707ff04f47b442db83c61b7442e89d082df043408592dd0a92227c2bf86b90d2a15ec372870105b60b5418882f30c3601840b789bf1396276c4e289b9136e14bc3a58607121e23341ff89b3037e179c6c081a11c050ffe8c4810b02c216642d9882513a105be8c4810b1f5a05bc9738161001e16642db85b307c6261c9ba890d121e244442788cd0fc2263c5278abf15f60ffc6a0498f931e295452584a507ea0d924c7caf7104a2ac24c3cfad16622c2c5328ad716a2013c4c3416f9f5a03f42bd861b021a042c44f898f123a2aec5858a81141e29940df804f02de4edc3ec949c82df042c6b58d6f1b0604440b791cc931f03f4086810b0ed64dd448892cb0fc2263c482804f0c0e2bdc7ab8f691efa29ac4f4820302722e2e0ff93ee920b290c4f08905039a071452d8e1d14252bde027949c931f2aa453889f3149e06fc9db42dba5ba46242bf86b90d2a1b944af808b05b625f47d689ad05d24dd448887e101ce01149eb81b50ad1241652393b713c1221658580fd199e2d447de87d901ce011402781b514c91ab651f854782d62992298c10b1d210b6e2bf86b925ba46244af85490e020b6c372869501162214297854726221e744df82b905ba1d2c485928f276a4dcc288850d1386228c4e442db8a92276c3808abb05b615fc35c92dd2312257c0458b310a62038c3ed928f0e022aec15c80d68a8f151c59889db15762c2c56b853105b60d2c25280e308e6221c3ee45478a8e2214356879d138122163ce89ca8d5b12943ce89bf138a0b741a589050e95152696e91890afe1ae434a857b0dca1c2c38482eb12be022c05284c90d5a221410685470a922bdc5688b2d13ae2c14252834b120a4dd22a4c97d133a151c8cb898f26ea129448245478a8e152257bc8850af615fc38492dd0d72462438582eb12be029426486ad0d2a1b94289820d15ee15262a4852f0a662e545614af7a5ba15ec2bf870b0e121ae4175918912be029426486ad041a144c07f88850ed6022c34a86e50f3a272c4e2883713810836279820c910b15ec2bf870925ba1ae48c4870b05d6257c05284c90d5a022c34a8b3113b62d8429880fd110920de252834b07ea20da442c76d01b22c2c279820d040226b456b83f10a2612941a58837910a20da356c57f0d724b748c4857b0e160bac4af808b0d2a1b943568af717161e7451f89ad0e422d8257bc9c315da1e767d682e90f3917662eb85d916951b6e0858a0114621b6c53c43e395ee0f8c303860516a12e5657989c51616129462a4b918c76333a36ec063081a51444e08ad70dba292a5c6c10d0216387a5c5c9b513ae1c844be4b6788ae021a4d4c4ab094a2c42356c8130d59143e287851113512d3e0e285e2965f006c4944b1d8ee21dbc5a34a3d821617ac51e814b027a42ca51ec10b1709283617d82ed0e1526ae9788ece934714fc8ff499b8c0a012c4808f69045e04f47ab4995825a18147b4498786960fba4c2c0fd02062d9a4bcc2eb04bd253617680da91af076497448c18a5a2e32417c9a5232e263c4c389950c0a167c8c5482b808e3ec2321c0df08b2023c04989608ad326b44c386dd13290c1e0ee864884c30cc41998405070908ae5a78901129903ee10a820481bb193c2c6872b0d12496c14580dd01f6204c10ac2f105fa033207dc5c50e56193c38582ad10250376327858d0e561a2492d828b0b8a174433186e5258a17d42038bab06660cdc5da8215045609842a182fd01ba1c4441582010942132426286cf287a029c7f6803b0c72541c0be800f01f60acc2b4897115aa2c745848b2f12f22304286852d07ea0c1c46b4569933626ac4cf8991132e1db428587230a5a0fd42b440dd842a4b145d5833704c20bf42a185c50b1a1cac2fa864f0d12101c1998bb50662496c14585d10cc61b94164870502fa190c31c81e103c62edc93986cf040213fc3a980dd1346266c4c289ab1322105425582c5105d03766b28ad5161228f4506894d07f2006c06e4753965e35944cf42618b8a1cac3278260845708542e2872b0c9e08ac130c70b01964d02115c2150b8a163439585f50c9e1a2492d828b18a608ac18981d7172908ae10a864f0b1a1cac34492c50b8a17d4203882b0a862e4210ac64f0b1a1cac34492c50b8a17d42038bab06660cdc5da925b05161d4c1158b8b0e221c2c29d82f70d561d9c130863904292e2e17581f104b91d4e20380a9014a13243a98b8b26811d4e17b86ab1af21d4c31a8766976b12ec3ab93410d52481a3abc5170a720802115c64f0b1a1cac3448bab0eae))) (q (ReplayFast.packedGroup 6 0x137651f869714690b062bd857f0e161194195810d02161b94264948f113e52643958425223e0654820909f030228fc50e8a131432068c0cc85e727150836232846f0afe04340dc8fe9057e109414b84c12312168c36f41f581ce024c0bd816f041a4c440fa42bf8d2e1a6c54f429796ba1a7454c41f5821a06e42bf8fe503ea11a43218a9f22121a5c2128a9900fe16ac9ed948e841b039c049816f0afe15ec086810b06c602a405282830dfa097c385830d06224c4481e820d14ca1a5c52f948f0e5644340ca818114250836086909b0af6068c30d910e81cf024c0b7857f0af60434073820d06c602a40528a5505061bf43858aab2622426c0b581a3144e1b74887420d821a06e4547931103eb04347f2824b2135039e0bd8b31012605bc086810b01ce07d410683630152029452a82830dfa097c555830d062205ac5138c6303290836598876b1f5a03f406c857f0af6043437281b9151e1a6459591890dc21b7c331820d12da4a7414b8b11121229d49d08709165a2e1c4ce84ef18f6080448183f106fe152444e42978cc619ec3408b2d14ea267413582c10d0e31ea106c08d021a23d47f48575250a0d6c9b38fe281cf2cc4049817b02de039c0fac1f5017202920fac575021a06e454786991656130426484c512da4bac0468fe281cf024c0b7810d041a039c1b181b9151e07d408692cd1eb507d6372817b1662083407381b50bfe314448887e105d23eb4071816f021a039c1b181b9151e024c125909d052e3a5a073c20d1662024c0bd8fad02de1b9452a82bf05d204347ad81a318a224443f080e70116092c0fa42bf82f629540278af284ef4bac1ea4247920e2c9a106c919041a478211cc2871719083606c816f012608341008b3102f615ec086806100b615141b181d5063606e454786991656462436f86e1048e08e4a6087d112da184c593808d0c023fba11cc0d90472358c1ea42478afe15ec395944f141a06ca11cc575021a0d0c7f19099176643e2106cb310aea15ec086952115e6016c204840f0686184c593860121fd066e2078612812705bc086819b02f609dc10680a91fe2024c7d686e516624dd4988911112221f84485888d1912372c89082391622137488d83e11cdd08e6106810d033605bc0548ff1011e05ec13b809312da3eb43728b3126ea24443f08c89008a42a40d08a55260a08e40da85ff048e03f403f8a75019a267415f83130376178a13bc10d033605bc10680a91fe22a3c6e5912108ce4c44888420d82de04340dc80a504070a0c0ffc6fd0199066e0bd816f03fe03340cd8203052a15fc2128fad021a1b940dc8277153e2a3c9ba89110fc2322410684672622422c865420da11643720cdc17b1f5a1b940b781ff019a0a5411980a90ce2024c598937512221f840858241206e15fc212888505c203f42ba8c890336002c85d8eef019e0d1c975837b0419066e019832f0f0e4ddc90681a703360ae40f644dd8dca0e3c27d8b230a021372338c57f084a221437286710f3a13ec5988b1f082a2d0a338c57520221344975900088e3341c8084235865e0cb48d041ff819a05bc0ff820392f202a20ffc295046a05ec7d680fd02de043437281b9153e2a3c3b582e926ea244448987e104ee190c03f8a691912422c022810b206e07fc10182ad27da06ec0cd81b114890ae60ff82030bc509de08681b90f3a2a7a11ac17b02de08cc17080a904ee2cc40498fe1046a033414a8b3108563eb40718dcb0fb61f7480988fd11ce11c433186710cf60ae45ae46718dca2d8463d89ac88e3042c7e7857f0af60434810945b18fa19c42668e4884ef1b9413b879c8573129c363427782160234049824112da40dc03f8a75040e43c422a90ba82f705bc08686e51396276c13b81b913760b8ca46890d0f8e05ec4aa84a929f905ee0b789db0572272413b80cd08e2272c372810d037226ec171948d12261a743b5807f137205ec12086f52622432a0bdc10d037226ec135810b1b423f847e7820327da06640bd8139136e26d44d9828d29f51bd64e5810d037226ec34e810b0482119c81b88f9040e111c37a4471939604340dc89bb0d3a3fc4988911108ce372c47c4277857227244ed876b139614bc0b7857f0af60434372808b06c602a405289b704660a0c26182e70dfa1c2c38989bf293213344e98697094e526c486891311ce221c23882772152068c0b59129136a1b7670e861484ef0434085924710f620740f58277056a1b1c689820727da066481b42b993b6272c0b7857f0af6043421584250dba0ae438989cf082a23e40dc8979a81e1bf247cc9cb021a02a44dd869d2242221686e824120251b764ed89cb02de15fc2bd86e50e16275c36e91890dfa26ec171948d121623f444286630cd62e344dc488593ae31ec4be46fd821a25e236ec9d70856272c2bf8575021a1a244e986650d2e1b7437a8f5901511bd6086912b21e206e4810824113751b7608680a512aa06e404790208573272c4ed86e50e0226fc16e86dd13a6526c485928f12fa0ae428693728dbb276c38089bf139605bc086810b23121bd434e86dd13751bd6086810b113e26e438089bf0afe10ac21289cb02de1bd405489bb03ce3fc4890808f08ce255488885ab1b32525a37ac701137e0434085918902de1b760dc825f06c602941868311136e523c395819502d6) (q (ReplayFast.packedGroup 6 0x129c086810b036253bc6a281d31436279c13d94470d96198c1188a69022241ec23290649313129c138869b1f66439436481a111d623346308631125606ec0d8446b963a024c62980a702162a3c595846b13ee234e05a816288d709c459385ff07e215ec2ce81cd0c6211ac30b414f8036053a235c8c911fa234c04982fd036235140ea8a27127611ac555890985ae34ea235c6e50df62cb44ce85d511250a86150810d01260bf412f855524e617fc085807502c211ac62f805712111e663cc8064930f09ec086892f12861a6c2ce81cd1d0643949a6912692f3042c2ce90e5211a249609e890092330fb4281941a921727ac3ea834b2319242602285630dc24c44049810d1b9603a499a89090a8e242c4f385010a421f5480c490b880221f40164909965627dc593893b08021674007890088d715ec02e840f0c2d0a862aa809324e60bf498885630116314c23586e102de05f403ac1ad00ea01720b7c0931b96043417e825f02161b9418b82b3054e05844068919151e2aac59589f704e20b5c3b7816f120a092c12282a11bbe507a482c903219643942d09422920704340858241209604fc893480d81160434085854708da2034442824115322a0c4f3876f094e09ec14d813f02721b246cd9312910b4444233912088db022c086810b176611bc2909063230204fc4f3446b808a024c0458dcb021a097c2ff93110ac61b942cc863b28ce015c0d6817d110e1b7c331872f11f2151c442852108de11b454a892f1512073c23548f9964e24ec5968c61133a232447e8c7a910f18ec2ba810b0b7616e41bf815e910b4c44189863b0bfe158c37286df0e5e1f6c43ec40500791f6e33182b30b3215d408585bd02be003c11687db10f62d2c480894890f731ec2898b9c8fb704344c689891316465c0f391108fa3042c0e9815f299206c23e5c1d30365136e26d8f388f0f1e1c4db804b12491e7620283a28f0f013c024892a8e4719e44ab46f5a312042c2d986728dbb103c205802c8d5b3f840d08f448d0f129c2528acc8ce320bc4c0464380de016a2f3c1d5036115262bf84c90d6a4a442ba84c325d640042ba84c325d644ec2ba84c325d615fc9ff846722a9151e7e985472196119c86e454788d211bc86045218486092ca2f450b9a0e3e9a280c10d1fa65184268c4d12021137680982431fd1136e0d18f42894706cc0da81d500b5118626080828867042c93844019d7610cc200445f8c86023c4aa4433827a3f62200c10b1d763efc0a38fc8876315d42df840b0acd07a608581e9028e052c7a3420d8342069c87041e982163d4c09e8f6482f707a4086817b1eb507a608681a1034e42920cec045034e06d452a417b83463df2049c093019905be0df81cd14aa51c459340938126039e38280ce81c700dc0ba40938afe15ec086810b02de024c07381e91662038c0dc8a8f0486091434c8b2b231205ec53a889f0e161c2414a8b8d099a1a042128fd71cee07b20bdc10d03722a3c122810b04863efc48c857f0af6079c55582071fbe168c7eb817b0e1213349e0417b82163efc2bd87150e021cac7ed819d03023f546bd8d3e81c705ec0f48b3105d23eb40b7857f0af61b9404583630152029452a82830dfa1c2c555816b01c6289c3f08e1d12222c9c301874c83eb299434b8a5e83d3039c049817b1f5a05bc08681f503720afc14b83b108021a740f481fd041a198c22f87010cf62a4c54684a3082a140426d887d0865117e08681b9057e0a5c200869d03d207f41068fad0afe15d42bd87090d222a6c98884c10cc6168c21584cd0d3a04340dc86e50a1623f466b84dd08c2117c803450b821a06e463d898a89bb1a743b580fd09ba20e4289898a89bb03641f88b8883d31a743b58295057e0a5c8c48fad01fa03642bf857b021a042c3728a6903d22e3444f8681102e198c3848a9b151a475c988850b0946137441c83f117251376251850b11fa4b4c39184330f9643aa200c10d03720afc14b91890afe2a7c121824509ba2a045c68681084a100226ec10b1f7e081c7ef85a308034c447e943b1812605bc08681f503720afc14b857b0afe042c385889f041a0b0633d8086841b462498b86de83eb024c0bd8fad02de15fc2bd810d02161b9404583630152029414186fd04be1c2c16a830d062207d43958195041a0b041d8889f080229aa1d8c2c101fa07f42008a47143a06f415e83b118a2178c48882730fc227a462c92e7004224c21d8c3b1155110063b580fd01c61f7c3ec87e10f3224443a684dd120a284c97385210042003c525892b038e100403444dd82d6181c51142c18d5a2aea106c4dd041a1a5c2a38aba841b2ad40b58a5e83eb05bc08680a9014a0a0c12f831105aa1bf41b1808b012605ec7d680fd0216523ca758671276a057c106876b0d2e2ad452f81f51409083607e8abb14ca2d74507876f03eb06fc6e693b681cf024c0bd8fad01fa05bc086810b0dca039c0fa8465041a0d8c05480a504660a0c37e825f061a0c44160854929d6372c9da85e68ce32a0434b8a7a8bcf043484f810b2082057c77b85e7027a283a2f3c697156a297c5028a7b034606642f3454982de05ec07e8fad0126039c0fa820d06c60294054823305061bf4086825f061a0c44160857b0afe1c2c232810b0e56065426e810d0a92168c88f4549821a042c0c085a32081) (ReplayFast.packedGroup 6 0x15ec4bc82a12312082c5a38305062a0c742aa809324e617fc085846d146a06542e88d4c88db0a848c4820b168e0c1404982fd0aaa49cc15a85ff048e2b942928405167e318456684a910ba1f52123c5d71a99082e1508305041623443db85d50bb201141238555012649cc1d4810323122c7417e82b50bfe0fc4253803f120e05e457d846d0a5a2462253c4a7048d176604982fd0aaa49cc150831d0af6430a2eac20b060a0a8404982fd0aaa49cc15a8315063a15d42bd810b0a4a17545108195131e17ca2eac8d10f6e231c94091890bfe0fc42bd8405167e185c98280450baa12a418489f68953042c25445d583960192292c8d10f6e0c14049855524e60a841f8857b038e185c982804500c90c264f9897f13d5082e182809305fa155493982b504160a8418a831d0bfe03640858309164e318469a859b0ba22b0c0ca873d080a289c2ec8adc86130c1404982fd0aaa49cc15a820b05420c5418e85ff0ac6042c25383090a4a17540ca85d107a634d457045d59462288463084050b36287a292c3150bfe0fc406c81c70a4a318469a86c10b36174439e8ae9080a2b42292d18907e215ec0858ae1080a2cfc30b8afb15924c141a580450f722804254c28d0056058a184c3050542462458e809305fa155493982b504160c5418e85ff06122abc1d48315063a0364085846d1a6a174c2e881950e7a28e2236c315063a15d42bd810b14622cd46b4819486130ea408183f10a4a140c44b8865249a036408583090ba2065439e8a310ba628e2184c50307e20eca182c2a123122c7404982fd0aaa49cc15a820b062a0c742ff856307e215d42bd810b0dca24ec4a18945094e11b449481950ba20f4c2f989350df224fc2928503060a23441fe88bb0c5a0c24495859b260a51440228918860b46244a284a7163a0fc444e948b060a247c141828d0762261c493446d92860c542ff83f101b215d42bd8179039211b44a4873d0ba217dc3178405118e185c49b893325024c14022897e88db175436088c911fa224c49042b5881e2692105c2a1062a155404992730416083e203863704ea00fa105c663054246241348315063a155404992730bfe4c441f8857f0af6042c48586f90e5610a41d38195041624ec4a189451252129c0e4820f0b3a166c493893305020a3449780a7123e0244280420f91861b2a105c10b05420c5418e890b0e56065437c809312ca462458e866304d2155493985ff0aea083c2cc85bb05020a341438821056a2c9c5558a27151e082c53a42b5894e1b2c47588ed119a1f246308a9529fa25ca107c10b05420c5418e81950af60e9c2bf84292312155404992730bfe0bf49888745041e09fc1448287014e51bc629804508d9083e37285ff02160c5418e81950e8a040c8c48b1d04d2083c41084a709521b1c54a8ab1146229e434d82b505ae071c91846c78e8a09a48c48821094e040c58e83f1039e219c34d86c711d623bc46686311a6a166c4e48a19121229aa4e4c1cf0206272450e82b505ae4fb24e4c20b0bae2a942028aa290cf462458e810b1526279c1468163005610144148953150d208658e8a99168e2ad451a820b14f512a6086810b10422a545588a3114f2079c34d81112095083e0858315063a06542bd83a705020a0ca37820f140228c453c89730222005c254420f821a06e404582830502042c18a831d032a462413485ff039e219c4108a7b156a28d415a8111041d2086253859d10421b2a433d189063a0fc42bd8a0513f6255c253852510ce127c4bcc0452185219e0819189163a17fc1f8857b10cd083e140828328de040c2bd83a723122c7413485ff07e2083c50289fb12ae129c29284a910cf006430b89f313d64c142028045123227ba254c10b1dbe3b4c0068ed8841f219c4ba84a9002e083a433c4a70b3a528c410c86718c11d160819189163a09a41f8810b16562c9c5558a27039e0adc4bc8a7504162a3c140828313ee51bc4b6859d0222005c76b420b856e073c08181e70f1e1d1446688211a6a06041054979a3122cac134827f050e2a3c4fb82d70b3a4a32485c2a1231215fc2ba82270d1511b6053846d140a27cc4f389570d360244268890a88db151c200846d12062a644bc8a9491f34a044bf47db924225c44a442a18aaa024c93982a1135a198c17e863b134a1664086825f0bfe4c442ba857b0dca372c4e484050c2e16f40e9817d062606c4159872f008a03a447c85470fb6148442849c98aaa024c93982a105fa18ec4d2803c8e1b2a1c5708aa50e1a29ba4dfc63b0aea16ec0e99466935b18ec2b185750af61b7c2dd88871353074c30b49a58af6234c02b8616931f259437c80d290a3262c43d8a9a90532a2457d8aa914e21c363b882d710510a86150846b880e103c01e42a1821a024c17e825f0542314c0538dcb0ac61b842aa927326220fc458e846b11a61c3454a8b47128609c434d84a7131a06c46a28afb03a628c42968a0110a22b242028ae118de2692428c4a70696006c2d08850931b15ec30b48cb8b424392386c8d30ac61b842bd88cb0e1a185a0a7c1cf025a09b40a7470d928a06c46a281d3140a00fc2028acd0e1a00b42cf801b1e25234e2bd85e70c2d232e2b186e10216232c2ce898d11a61f524c6c57b080a185c4c4cd45007d232e086825f0bfe0fc42bd8989125e318446588e70c2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2302142d1890aea4adc2df802f0f660c7418780b1012615fc2bd810d17921ac40dc8829036203e4688884d105e127c1f191cf050920a604180f108a204348c4857f0d6206e418e830f1052015c0d992f3105f387401d4829a31215d42df802f25220c749cd805d2776127c1f182be8f671ecc410c27f01011f6e2bf857b0a7a150c38947cb8afe04342a180ed0f731ac40dc47b3a56e462418a809301b20a4c3d985431792089c39e47b382160c5418e81950162036410093350106010422583d48e5b14842a342c1971a0202058c0b1080e103c3968e1d007d053e44f82c0828304340859350816315d4086810b016246240a0840d0e5a227c0a785bd0c5e02020a7c72d029e024c05881412312158c2bf86e10dc61ae439782f500f605f2396c14f1792024a0d2c529050a40cc0a390888283024c0a78563016246240a085990afe1b8435c82f512be026c086810b1792227ca5080848283024c0a780b12312158c2bf85750af60434085803d028206942fa889f0e561b7c35c82f525b6257a0d2c57f0af617c45d74141807a10141d4814f016206948c493110aea0ee401d81790d0e083444085bd07c601740a0420d8afe15ec42081d90e160b4c0be41419f62469c8c583e1041a0502343c10b061a477a150c5750af61cb20e5c89f010106962bd86128163053c2bd8613029e024c2bf86b10162069414b81cb05420f8c17c88810d0e1e76202803e8e8f2bfc2ce8afa8d0f024c0a7857f0d6202c40d2829703960a841f1813905f206cc18e81b50ac600b466d929c8ce32b5c564860314950a8615090ed0216424c17c81b5110204e40228567237204fc4938a010faa2774202824713dd0a8602e82a0834b043417a81a485434c442bd8fb9232643b40d08a55149e0d2c1f08a4b0f3a46c214bc2a1052e2caa0e5c52f07c6072c146862e839710242068575068616e498881cb00f20afa0e5c5750b7215fc3588670816315fc0a786b12622024c2ba857b0162103420485b90686184c0e5946f0a5e0f8c15f8671941e28144fb87d50d2e46e2297c2f91b7d0afe0858529057d127e05385750b7215fc3588a0512ae1f5415091ef20310afe08589932111072e2aa810b0396077c0b180a702c201cc6fb40b18afe053c3588555012615ec08580b10396029c15f802b06fe184c09c805d01f20c3c1888160857f15542bd810b0c2604e402e80f9061e0c440af42a1857e2cc434c8a8e83970bd4812413985f21f2a058c57f029e1ac498883f10af61b94a3780b1080a184c1d182a10272283c4938a0113ee27cc29781cf0d2e18043a391932362243c1f087988273053ca3782a10ace15fc358810b02722d44593894312e61a5c0e58017093e3b7c09f8eee8273053ca3780b1054215ec309835b0ace15fc35881cd0b3a1a1c24f897b027219c44b4449f802e127a343c94f1276514434b86718c0246e2150c57b0c26159c5ae8b47128a25d45028aff002e180414240b1a8de053c15080b103eb07d45a3859f159907d62ce85a1159102c60a7946f0542473c2b3857f0d623cb4058813992da25ec34b89748163042c76b8ee902724c44789857f029e1ac4796944907e2024c086849f168e2cac4a28a9908de0bd412f80b1142e06840fa449f9e5a053c24f894f0d2e24ea24fcee91e5a51241f88093021a19c45938a8f05ea06e412f808b142e127c0d08a548ce34c4478984651b963c7a150c5670afe1ac45078a05124e27dc4ab87d513d61a5c00c8f2c84fb09f45c1428582163b6c1428eec816309e40e58067093e1ecc59587c70d0e02c2105c08b1161053e3dc820b029e1aac235875101260bf4988855502161b9401d803d1102101459f805d0542531401581630ce2208433189710102020c34287db16962d5c5828a61141216744cd48218216043495c80808f7315d4105814f0d56208437c846b1052102420683431b961ee2414c57b081215d42f99234904311ac2ba84090afe15ec3c785f31e361c423dcc56301b215fc2ba868b16cd053e0a787b78df21e3e37d80d28e1b24bc0f3893080d3149c08180690e1a1ebc1c885031d1d1b2e49b8103105117660868afb152a2ac453c81e717e1143e50089e713d227943b8878e829f15fc10586b5231211ac3a8869501260bf498885630aea1b942ec8137029e1edc440803d081a01bc2de882f18a61b8c07f808b0cc625c45968b4b15d22c1456887710a1e1b2a3dbc6e50126082c3a8846b0afe1ad42ec814f00811d161c88a2a829f04dc8c493110ac615d420284090b7a1b8c331803b026e15d42de82fd110220bc4b887db16962c145688a9b14c218140a746cb8a5a20da2ecc5d9081a21f2363cba5255117662bf820b0d6a4624235869501261764204806f18a6029c045862f140227dc4f789f313d626043b8852d0a1e03fc41b462f8216077c010815e8bb3024c17e820b0ea218bc02e8c53014e02d42ec4365894a0d92317c1b3036a220486445d98afe082c35a918908d6024c17e85630dca17640be862f0d83076401d462fa31215d42de85d59302282437182c70ba917668c48575062e0acc97385bd1302282437185d58cc621ea292c4070079129e2bf94e088db101c71c430583ae06ca150c2fd063a094c0d9820f80ba314a105c09305fa155493982a1062a0ad4107809305fa155493982a1063a) (q (ReplayFast.packedGroup 6 0x1c8604980d90aea15ec39580dd258a17d425b95368d932a642d08a848387070c0e7892a8d030434085889f2312024c5e4868128851a1634280828d031a0404146838d521d9a33ec0ad007d1826049854101b212e443e82008b4b25dc4b889508997024c2a0857f0af6314ca4a927c87eb0be40d942858126028408682f504e3097411ac283104105be5448a450c0e2a7a0a7c4c90aea26842df854916562a3c56189f72142168448190e48163040c080891e812702c406c814f04020fd404940ad83b6074402e4093812602b40778285046a09c40b784cb0a0343240be44cb8afe15ec397867c84e308d42bf8093015a03bc086828501d2097435a814f0aea09c43b3820b02fa0b4c167868a84e315fc04980ad01de043414280e904ba1ad402293111b9615d42bd810b052e08341388b1d0c2616ec440805d07c601ac8769193203a424c74991b7237220fc79842358afe024c05680ef021a0a14074825d0d6a4cd49888dcb016203640a78201094215ec08586e502de0a5c265820d257208d4138861311020f8c8c98da3203909c62bf857b1c3a07745dc42358afe1ad414b8235262204340858b2b151e2cc457989f714ea09c4171853328b61d2c486890511ce166436444cb812602b4077810d050a03a412e816f052e02c406c814f0402128437284cb16562a3c4ce8b3115e6289c3b7827101fe0b8c29982c30e96243448988e727da1b240dd81c90b3214042578b26899702b4049816f050a03bc26590c90a0315fc2bd831302fa1cc438544cb812605bc2bf80ad01de043414280e904ba1ad499a93111b9602c406c814f040215ec02083d52192420401d831302fa4b9c02b871305661694266880d0a0105be2bf8093015a03bc086828501d2097435a814f0af61d9c105817d09960b3c0b7861705af015c01d416f821a132c04980ad01de0a140a7857f01d2097435a8767041605f416782b306261edc62f850d0ede05bc547899d165a2aac52a8a2704e203fc28982d7037a1a0a0b7cdcb2622024c05680e901de0434142825d029e15fc35a876704160c4c265817d059e317c286857b0f6e1c4426682b3266a02c406c82010dca151c280816f0c6a182434d86ab84822212304c0d913162a6c50d88510e4219945438a8d08a20f52280c501150629140b58a1a8a034c442bf86b50a8e1434250810d04e21a6c28084dd201615248cb895b0c12335a286ca5f156a05ac51a44cb829e02c406c820105cb02042618086841715ec0d68d96815b02c406c814f0402024c1728c530172024c1728c5301160bf4058814f050a043437280a704be1a543a886ab0102143405684cb0b32082a393cb5712e2269a265c0b101b2053c1008645093f113406e420b8dca02c4142814f05ca024c629808b021a0bf4053825f0d2a1d4435580810a1a02b406c82010416098e22684ca8417024c1728c53014e0a1408682fd04be1aac04586e50162053c34a87510102143405681b50cc60364100857f0aea12fc06e868904c61bec10540ad81b20804250810d02162e9411892b90c92191c159888b010616642e884bf1c62003c056896d12ea25a44a88967093e25da056c0ad04fa1f145ab89a711fa144c393450d81020a140869335016203640a785750af6042c286823125720b4404184510bea0f5491a450d81260b9462980a7050a043417e825f0d5602c40a7857f0aea143434494f90f1d143606c844d04010b9605880d9029e080417292dd07eb132423042e585ca024c05880d9029e0804142857f0af6043408585590fb603e4a4a82d5061a0be438583f501060204342823087eb128426384c30a922b0c588899d16622bcc52a80ff0a1a0fd4299860711211f6e05c80a68ab304349c442e5812602c406c814f04020a142bf857b021a1a542ac80cb0e164e2406c8201021a042c17282968ab31a5406994d90dfa029c2648296829f0a14049857f0af6043408585530a7a150c3ed83a70e120bbc166855901e203b412e86b910520a5c0a786de905315ec4148613036a0f8c07b482983c620ba142c0b1012603642bf857b061e0c748c4828505061ad441484c70402150c078933517920a5c0d8884d01ee0f8c70e80c11c6103de87680f7236120a614280b1012620a406091890aea0a342df8283063a0c3c06c8841018a0802420c57f0d6a15ec085854301e20a5c0d8884d0c920f8c294909290534a446e5857f23120a1414186b5051a0c7418780b1012603642bd810d13ce28144fb869b1052080407880ed266a27cc0d885470a162e3c426824117f520a614689f70506279c8c48a050d3602fc2a447cba39e249ca2b89568f67043408593811cca27aa142c7b30162024c06c82850f961cac06e8bc9097e150c10047cb850a372c3d99189063a0c3c058809301b215fc2bd810d02161f2c13f86b5014e020c25f820108ae150c07883390cea2f2414b81b109a2213402084211c3a53c41f191bb225243b48498aa123711f2e14292b7231202c404980d905261f2c9838200850b0a1441080a6850b208414247298e561a2a142c093050a150c2bf91890d6a4adc05880d90402132c25087b30ba21b94228898f0afe1ad42ba85bf005e4a44414884112ae27dc4f589f323de1ca2420c10d0216100477f8e65106f091412090ba90532a645428a8f13162a2454d849f8ede) (ReplayFast.packedGroup 6 0x9d403c80ad0126036425e85298e9e080224cc89f010d072e00c827500f215d404980d9021a042c24c85bd0b72008425d820103961d2a24cc01904ea01e404980d91c3a1d2c10084b716750c0e5f8817b149d09d600c830304ea01bc049857f0af60434085849911020c3c34382ed05f62834395871325724e7c04344998606006413a806f012603642bf857b09323874308874b0e12143e100939f2995126600c806f060f024c06c857b0c2614fc265427584ea06d2181c019007215d41a180ad0af60c1c1c48303016616f430b83cb147a27821e5c1a7034a27cc02789b2860f02b40304303807215d41a181db0af6042c1c4807d16320d5c30b8f8d00d2293c96780b313c216f424c8147135502ce2ba810b02c61f4c8c485b880d3068c7ae406583463d7a00cc0ad012601942b184b7097612f425c802b003201a41e580b2850b068c75240b3832e01640858163060e0a1420181a70ba901a60568019032e01640498065097212f40158575097601a42df87cb060602cc0d08eb08607024c03284bd097200ac03487cb0aea12ec2df8ee90167100c0498065097215d425d84bd005601a42df856303ba4bf42f6803c8033024c03284b9097a00ac2a985750ac62bc425d84b702160c0c28781d902c61f4c43f85b9061e3874323830514c217444958a4b14a6257452180190165143e01585750b7e1f2c78385750b7e08340e88649080707d43ea43038126019425c84bd005612ec05680690606083402d82748607024c03284bd097200ac03487cb0aea12ec2df85530ac62bc478342758afe15ec6a28a0d0eb23874309420d9496297c2d089e080d312e425d85750216058c3e9953b0b720c5413a4065815a042c1068e1d05a60194034805b131a07446a2856503290a860d18f468387068c7b54109806e0422034c0650b3208341698e1d015a0364086810b00b606d4342806907c63d5c7b48f7d03861a1c0ca88f3063a0764673825f1f72090c4978a95124a279a0e1c20d0be200f2034c065041a387404980d90aea14fc1008069082216e42f886870d0501a606c857b0126083437c83a70a7e080437d80ad00b606d4342806505a638741bf840503860c3c61d80688387024c29f87d30ace510c34182a10d0d01a61b7837f06b61664085831d231206541d885d110fe1764181850e80cb08341698e1d015a024c06c857f0af6042c372806503b2058c0b08281032a003c187918909520a34143872b0be20d6c051805b18c6351430b868508061acc29f86fb0df208041f883710bb2143c53b81c300d21b2a201c57b0c2e116408584031b5e0f8a201cfb11eae3da47db8f431b823ee2032c40300ca02b404981e9005a00f446a80ce8a1f043449694510e1a2fc2201c20d1c3a02b42bd840300b6351430b4403841a38742bd87590c250ff6628874913a61a644dd4065841a0b4c70e80ad021a042c4c289271402073c03281d1032a174439585f10a5227bc2ff83fd1a9a23340228d45260a429c17692b90a1d01965008403039e02b44d986e513c2011c03287af25961f6439386f913f614ac9f4472791b6314450745d59eca068c7d84529841a387405689b30ba214a44f0805b036914a65008927008e1e1c6a6420d81b21d2c1008525041907a602d81b50216069429481e909323a8c09f8ea4841b03643a58201015a024c2ba857b0dca1f14343803d0e4e016c6a28617101a4624341820d07c600b42de81a50ba920362bd861702162cfc3c781d9095205823e2c5750af63aca393c09309721c9a3c7c78f05091ede23d82008f1f00b42b380590a521d9c4f08a010f0f18144f9476783ea12623a5c0930afe15ec29c93928e4f024c06c857f0af6101446a939304011a163c389c5126e011c5274681840241d4a6545298f0e069c52743ff87fe3ad20d2c10b034912660f48eb0850b15d42de802d02160a140fa852921110a162ba85bd00b226cc49389e10faa20aa056c0ad0126150406c86810402102402080ad0126150406c8681040210341ab807b09320a142bf84f9092e125407586850df20b4c359918902f91a1604986810a8202b406c8201081a0d5c24c84f9092e027420784090aea15ec2f9923501011a062d28092899716941004499815a024c2a080d90afe15d42bd86810e2212641008409081e17cc78d44998932024c2a094d9013a132a340c7b70af6126405682850126150406c857f0aea1c4c17785e70d0208042068409081e0d0c03d80790626462415f46818932024c2bd857f0e260bbc83984ca8c132acc6334499812612642d2c4bd099712dc04143cb8796021215fc57f0d6615ec30d83570aea042c2dc83e302c60afc4f38a050faa283c34c91b8893302b4049854101b201bc10040ad850a024c2a0857f0c1202b404e84bd0b4a12641ab849d0d661d4402e83f502720c74016929c8933169404980ad097a027414285410afe132c62986b309311696086810b012602b404e8609097a16945e4889f292e00b48c4857f0af6021ca50815b06261c4c27c83571a3116962a08357086b1aa424e43cb8aea4dbc9ca40ad810200ec01e80d9015a17c434288f2815b10d4049854101b215ec086810b0dca1a045e482fd010612dc10083d3015a38b46298d45174a022c30b866324e6169439386951a5502b608583cb015a38b2398c4070745))) (q (ReplayFast.packedGroup 6 0x44c999408d81fa006417082bd13d62774502895709621dbc04680af0f9206f418582c5056e282437d89e8837b07240de8a010c22278215ec10d0216100477f808d1cca25d44b382450482232a136c289014626cc13689ba84f712e4295820100b6102c861426d851225549b789c10802007477f40e5815a039413689db0a662712136c5350a6e2c2a072c07500420c3c086810b174a15ec072804504d706c430d40e58dca00842ff8075038e09a48c4828901ca01d414480ad038e008413485ff00321b944da89b313b626ec4aa81c505c604042f182c312f9039613580e519120b8454f426b8fba1f843e3891118a22d7454f897b011a12d4057423f821604345d280210bfe02b404980d90af61b9429185390a7e1d2c294809f0c3622a444f948705da06c42f48045024b09b44e18aed28e6314203ac0210bfe0064056809301b215ec3728075097208fc2aa85230a7214fc3a5852907fa027c30d873d05da075ca2785e902fa06c40928269008a09b41358a6e84db09ec13680e50fbe1f8443789110e9a2c2c1f68b4284f727144e7850307da0e44491886a84db03f418082e905c22c2c5ae8b43153e0fcc48c8283096a25ea135c9c314422bb44f780fd057a0ba45a7423f812601d425c80d90032080411ec52b0f3904463358a7c80eb008404980d9047a0c5c03a81110c721cf43a584ca822301d41838020813f14fc3094075847a0c74188809f004217fc00c80ad012615fc2ba83f10aaa158ca3680730c7e01d41ab86e30806234c34184952882044411f826b14d229b4496801b289109ae086810b057a3cac5978a1e847f279415e89dc82231b6c08889e713ca27ac4d98a05124e261413582e127ed04462018110847b08f42ec850f012612f401080d907fa08041ab809f28da17743418495015a13e406a423d8a1e0c541894111822209b413d8a9882231b6c085947f0be24a342f5811128921ecc11e823f21c9044650d811114d117c60858d171b9101ce01686dd00e6234a287c0930bb212f401080d90af6143c0be87590be217dc10045f180421d642bd85f10d95143e04f85d9016e143a365c02101b215fc2bd870b0e7a18dc309450f8042024c25e83570a1e4624341868109391a0e2bf8de08d0302b43a780928a1f0084049857b0a1e05f429f85f78a5217c6176861a8bb3027c01080ad012615ec0518293010612dc287853f0a520ff4a42861a8a1f008404980d90afe0d5c100849d28da1d4455b43fd8e960b342944293a3120a4a04fc0210af6027c3ac82f30c35027e04983fd27aa027c04243fd821a00bc9f18b64813f024c25b8d5f0101008604f802105060ff204fc093004230fc0e3810d0a1e353c04f80808a1f008400c809301b215fc2ba857b0a1e05f417585290e161c4c39e868109f217541ab88d5081617da2eac5632a72096c24a450f80420c34049895f013e0ff604081c7812615fc2bd810d02162e9413f94eb1bfa08c435782d10e15070e08581d302be0c3c0d9404d834240ca010c019015a024c06c857f0aea15ec01081b50946016c18682ed05f6283429487130e7a143c2079504804300640568021009a070c50989b7149e291449582e10a6a0fe40e381cb839603920e1c04d00424cd4056806100320a841f280cd054e070c0a08a71137228644968535037a0fe416fd3e903971e643ef41c3852a018415081c302f60f9405185d8809b02b406680ad00c24cd40108295054e0134134918907fa0b7c0a080a30baa072c0bd81c30bb3176448b8c1c8bb301840bd84db04823d84196921a839702b403080a30baa006450989b7149e29140e58a5f12ba14d43b7817f1a3d1756086810b1e8e3d241508a591e6d0ff614a80ad00c24cd4010810b07fa3d3c15091da87fb01348c48021015a018400c83e5142626dc5278a450396297c93f82bd0a6a1dbc1468d1f12b90f960bd820703850b7e05680610032290c53889b914d2286453d82a101fa0b8429a81bd0ede4fa43ec817f27dd013601080ad00c200645c6831303be078c02682df03860a841038a7914e229a44ca89e48543042c1508f568387070c7db42df942626dc5278a451486278452d80fd05c214d413582bd1f7a1f64072404d821a042c7a4817b24fe290a010c0ad283a008402641cb8032284c0dd81c503920c4c4f08a5b071205749dd404d815a26dc527804d1229008605682750d0a4cd400c809301b2042c37281a705be175401089c5136a06f40e589b3025a09b470190d520660f841f2817f218e178c1ab89db0a7e14aa0e5c019015a26d434280930dca077c189826923120a3414389d312aa072c3b78101096a0af49f7936b2596239c1fe89db13461bec34a86e913ad00860d380ad04ea1a1403080190aea042c0278a230bb22bec2f8831323121a0c010807d02c610342dc4021a3122bfc012802102ba2afc05189690b36023480b46838aea27cc2dd812d0e8e43822f8c1a70d0a043408581df174a27cc0e5812d022240ca2ecc0ad0aea103c1c481e30c920c4c8c4815d0b7e27cc011812d014625a40468fdc8bab26f40278aa88a5712e420682008a53024c2bf857b0a724dea0e5ca4314e2013c4dc4019815a024c06c8019039612e420685288867090c1228fdc84eb26ec544804f1489072e13a81cb0a5610cc95b802e86070434181452b8032) (q (ReplayFast.packedGroup 6 0x10ac05742e38aaa1752162c9bf110d06762ff819c857b00dc8f542b98cb24f3a13dc33525f509de15493c28223165c088426d850e235a11fc64d2411082e171948c839708bc44741c9806e05ca0e3c587241506ee1668bf4833712fca4941258d6a14fc3594111a57a0f440c88d4318d62ca495f8110804b10340129298822339c42cb86771aaa30c42fc85fb0b862ca2073c32f10ed024e8ee809306a1039635c86b31c8654e42a080ad89760802049d1c511ca025c00e8132811b102413b402185f20bcc05140198126169400c80e5011a0af40108019011a4b140728111008a02b404980d90af60804294823d025e1a140f18646811b03940888045011a0084056809301b215d42bd84070eae08041d3853f0e9614a49a086ff095e039c1c4823d0d09039e823837d0cf616fa072c111008a03940468019015a024c06c857b021a042c37280e7040214fc3a5809f036a27844db8a4f14b60f8c532947f07ee314448788cd0c6216642ce8a5f2312528424c40e78aaa066c2bd8613015a039c066411181ca008400c80ad01260444092819b0a7214fc29493410376018417684a28377042c0da8a1307c63d5c0c08fb4833703940468021003202b404980d90aea0804390819b080a102401685bd00b607a40da89e08337190c2bd83a301b206d45098a4f149a296c2eb81c706ae14ac01f4125803203640cd811101ca008405680930aaa148c29c853f26821c3c32389b7149e29940dd81e305d224ac1fc81ca8223036409281c9080e04420e4c125011a0084056809301b215d42bd809f199e0804202840906ae16f402d849504da3f342018f88824b0234056809301b215d42bd81c900b6049404f8ccf0c2614ac1ab85bd092a082c136827b0df208fa13dc021012615fc2ba857b27be1c42136d1890ee508fe9cb8020841700843829396824b02b40e48061035e036402d820b0bfe024c372840f0c220804291853907fa05f48c481248393024c06c857b03920804294809f025e08f61768d7c839300642bd82bd0c26185c3ac85e7007d039600c809301b215ec0cb80e5025e185c0cdc201081e101c01f40e5815a065c03080e50042006404980d90af60a840cd82010a7214fc3a583a72682072411e83e31f4a3ed40c08a230e8a288211ec0930a7e008429c9341047338e432341c98e2a00849a080ad032e018400c83a903920f8c6db81e3007507261508fa51f6a0cb46ba419b815a065c03080e50542023401080190aea155439081c9080e101420485bd06ae00b40f489dd13e636140cd41c98aea00fc206834300d301a47c640e5832e02b404980d90af6039409782010af6185c2078684825f14fc30d40e5834e01140108019012615ec0d080e50a7214fc1d3934121aa08e4873848d090203dc8ac936481cb068402681a700420064056872121ce06044da804f144502360108019015a024c2bd86e5026e02340728197025e155429185390a7e14a403083a726820a5498583e303921a140ef807d004a0d5c11cc04d0342439c86a90c703020f8451141c982f60a847d28fb51ed2360401b8181033e06640ba8a3f10020ae4746412f8af604bc0e4404d834e042c02641c981b2080400c8093047a08e405680e5032e0364100806100420064390808d012611641ab826d0392071c2eb823f032e1a140278409138507260498459015a0064010808d01ca03641008721047209b40cb81c90d0a069c2048adb0bae068487341c98126116405680190042023407280d904021c8411c826d032e01840e4840915b6175c7b381a31f6907261ab8093004208e430e94cf02160722136c19700c215d44da8a23009e18147c692eb1f9a10ac6b68faa847302b407280d90402008400c8721011a08e4136827b057b103c01f427b832e01844e88a3102162bec02782a103360d5c1b7837102c509b60cb8061080e10142048afb14620d5c342823f83360a8211cc02101b20804049810b09ea06f42038238837b15ec1d140e58042024c06c857b01ca06f427a83a709de080411f873114b508fe30e80d9040215ec08583a30473101420483570393125424b8d2f1096058a0dec68100320394509808d004202b406c82010e4201840de840d0812103c5268a5b149e0d5c2eb81c7838e07248c783e722ed07261f483e1235d071e085819b1ea906f60308a13021600fc2028a4f0d0a0d5c0cd8f571e9e0f7c7a6419b833606047cc419b830237c47da40e5811a02b406c81b503a6070c0d982ed0a525324100408d81ca02b406c808d02231a04100408d8af6184c30d810b011a5194982867281cb02b404980d90a7e1d643a88fa9040203940e981b10fa254841ab828d01461272072c0d9012614fc100857b0216185ca33840b081e12a433940af822229f43328a7a811b066c02d407585da3752010c075004208e4040801900ea0a34317803a8043024c05785a50a5201d401080ad0126036408582010d960c3418b8315011a2e440b040af815a14a403a8021012603643ac8751099615ec046863f135102362b1902501b215ec046828d014609ec1ab849c811b042c4d6816080eb02b403a808d171a0332046c075047e043408581c7174a008400c80ad012603642bd830f04d2462414486830146319c072827b26de09b404689171436279c36489612466100477c8ee91dae) (ReplayFast.packedGroup 6 0x89490983c503fa07dc0a494cd065e0cac8c39108878b00641129213065e0cac1e2859709ea44c21e2c019044a17343a88655010a0cbc1958003078a460c898918520c60604a0b811f23021f9c8e28ddb21810f1600c8225299a484a112c32d065e0cac8b9912f088a08921dbc1811a150896195832d065e4fd48b94149a99e05220c1c1a30d4d05260a49335065e0cb43d98593065645cc29f864f00320ca42c186f70306087e310844883072e5c67986a90ee60dac6b14149a99e0064197832b0292060c6d385ad2261060e00c85ad0f6505260c18019065a0cac1979173029244c20c1d3c9065a0cbc1db821f0cc600643728225052a0f141d481490a72148c2aa8085065a0cbc8cd919d03062f7c8cc4183865a001419785990c3e19145a98afd166e181c0bb85df1002060c45c84d70bb50f1629c80852a66164c196832f2336467422a83cc844b087c2478539091a193c3728085065a0cbc19587130b9a466c72f8e61233a221c806835717be0db43e791991e2e187c1498afd166e2d2435f895315c60cb4197900d233a466c2c98bdf06ae46642f1829306b60ce430f868f169233fc5a98afd0d3241bc3038a971a9208949fe8a5c843f193c196832f043e0f141e3919d087e188410087570d4510fe042832d065e466c2c983cd08920d9c1a143cda7060cbc1968f17067e4b041ad836b20de33fc8cc43c78b9a1c4c31084e4878b0cb419783b7a1c644fa10fc3b721c6087a1ddc3bb2a61087e1d48295010a0cb4002832f0006466c3d9919d219e087c83781a3030249242ef87f1026e18746699198843f0a543d98593065a0cbc0d18143265a087c88943b7810a0cb419791bf23364674197832d0f66164c9c18f1706ae2f7c310835b2332112467f92c120dd021644580851ba6171c1db8757074d044632d84e128050216042835702220cb404287b3090e45242448ff70902222c22c83a5078a0f1c055844701050f1e3d986510b1a1f0404b86bb078e080421f87330d110f1e93a87f7065a0dbc1b891411e064b1c85743c5810a044419687b30902222c1e28f0306e2080406c88dd0f650f161968111010a1ecc2448ff7090e45241d284811116116400783af077b0f5c10043af865a451c1ad914906de10348a093a30d7a31b43e0894711b2005c74043a5865a092c857411187a20442149c32d065e46641ad86bb219e092c31541118b1e0d1c2c7808511160d0c1b3952708aa02142c7834306ce4e7c1b583a511160cb4197919f077a04442ee87751c4e1b8c3b4829282230cb4197836b2332163c9c18f1706b60cac59e8b0115ce149c1f983af10c24a041f585ff022241bc0a581631ae10ef6042858f06860dac196832f074a46641b386bd2342123422843a58b8e50cc1de8621273e0e92042c32d065e0cac04291310cea45ca042c0851a06021444584e902090216196832b225e163c04283c7068e07ae195832d088a44ba042c08501560cac196912f0b1e222c22c84452a3e5104a8e834710a2441c328917f079a45f48bd82010a7e12148028245012e1f043df86bd11c245d4824944f22f10216195832d225e163c4458085088a54d41a3408586560cb4897832f08b2120c29c853f110e1214802844506560cb49e99107048a0cac19693d3220e44bc2c7951d272e45fc042917b03fa07ac40a8823078a31b48bc944f22e91f0604b87c10d49222e25c84b7285a4f24195832f2262313c2e38c68910f4684240917c90f70e8c28b83a690ef03a4a90486f9bce47d48e84867865a00d49aa485d98a60392428c6572881212e2be929a9083499441fc7910e9120be1b68d62905730bca5d8ba88fb32e142f587d9029642ca3e4c0870f92020a0b6d27b269205b46cf48298b6a4d0a408c1fb059207da2d3c2cf010d13be2fe88110b4d09ae3b1826a89d313a4277480da48a37fa1e0c3c1076e08023f0cba9297a1d8c30b8311103d1f7e14f8e848d4f092c35382488fbb092c98c86a7a1be1a9a3ecc13d0bd51f567b881a12131169e0a385a68fa33a9c0d08ee08f930a246bf47c786ae4c4424794908e5f193c397868a822f045c90847c588ca3baa3d9c32f065a44fa3ccd4030401106e09f841a8f1b0cb401a92668f0f07f43f5476f844250523a5c45919b51d26937940727e51d1e10c8d1c8e8b0f848e5473184860c7e14f831e8e4f00646b345d9840e1762390c3c906811c4617694ae8e1f10243ab470d93c62784004470986664c2237fc287290d1bee14480da8dd3255c00446db81d203322e1c4b9092d08ee2e1858504751b2e01981a10f190c8e01d803d02f20c8a364c5710ade3362216c7511ac2359c21686b28d070a940be8213049e1de20a4c5cd02911a0633486a48cff0da46ec4643828e2ec2318cd4f214d17e61df83408bef12f45d045f182962de22f4c3cf0681178e3e783568bb30604a848d888bab002c76044eb89d612a22ddc2ef00b1161e01b8edc8a6f165c03f822301924baa29ac5bf265216e2294d30f0b7101a6034850f8342069c85b421b8436021a277c4df0401132e10384a8896b002c73e44b18c7a16ea1fcc19b06720fe2257c1f929e65082254c14b00160472216c67f27e10ff6188950e87f31554a4f424d84de0932081c1031cb50fb6226939887cb0cbc216430b87ca0a82183c59529cd0c061479488815f)))) (q (q (ReplayFast.packedGroup 6 0x42bc39f81330c321fd40cb91d724ee41a40bb4089804a313c196809f090e45242448ff709c2452c09b8459228a1d042cb4043804a13e2013c137013e009c0128321065a313c243914909123fdc24084750652000c22c820109f20dc478183a5075e2dfc87b934520a21e1c0444025813e009423a8477096e12e4a5285a0804b0ef404f8043087a0f5c01287c8877b027c021855d0aa200941de4043865a0cac04f8043088602148bb84e122fe10fc39a917b0e2e246c951443f8b2610fc9cb44438902188410043d7813e11141eb855d065a0cac042809f091245dc270917f088645ec39a871712362372221c443013d0f5e04f848504020c8606c88dc804b0094013809f17420c841eb806b097216b48f1849c804f027c19485db004d16b624285ac8bb71114004857527b1009e14684bd013e313c244929d004e0d5a2e7c32d229204dc2cbc7dd215d13e61ab8c4e89cb46b48d287172351110e2c9865126e10f36196832b010a45dc270917f0e2a1c5c8bd85930ca247e216cc32d065645ec8be837d274617a2021c445013d009604f84e1010a0cb41958043090e120c245847722fe44bc8bb8f9305b245ec38b832103d60ef42ae873500490ef610084f90b9e16241c5402596361c840128769160e252c272804b10a6298a190c32d0656021404f848709c2120c23b912f088a0cb4195917722fe44bc16c917b0e2e195c09b8003208e37741908597084e41842668de316362d64334811d0fd24a24377873f0d6608cc73d90be864313e41e692ea85b3164c221921f09f252449754043813e0ef4021832107ae0b6424284790b5b5494195832d22fa02148bb84e122fe45ec38b85db040210f42e785ad208e4e8c28c85e98a3a45d22edc3c906ee20ec27f45ad887a52dc27c42d986560cb48be808522ee13848bf809f05b212e41be849d22ea154429c9397274616b216cc09f26b6027c16c84fe87af11d4240836d0b9e0804222872086430c8404f8137010a0cb46279149228641442448ff7215e000c12581811f950c8608588dd013d010e04f832d06563c4478183d709020c8401280428b9f10f42f443d788ea1224240844507ae1c8410043bd877a027c00788dd02d3042c0b14043890211d404283670402549c1e7930100860764a0681688b5b45ec39a859a8b43168404f44ff86560cb48ba917d010a45dc89784e122fe305c27f917a8b430cac196917522fa02148bb912f09c245fc2228d631306305c8bd859b8e2e147635e8b58877b027c09b832d06560ef4897917d0b1213e416c832b065a44bc6768f93010a138422c835b06ea080429c8541090a4014222832d065645dc8bf800327a6441c1229397267e1cd48bd87a30e2e007c583804913b113e621e92fe877b003c04f8475091212041ab836f07790c861b5832084db1ecc196832b065e2f7c8b9409f865a0cbc3d9832b22e62f7c3d9851d08aa0cb4197919904da0214195917309f220a4218851d0f660db478b836709724684194859b29ca0804806809f052616762bd95230b9e2e5a2cdc7b30b264bfa218c32f065a4684042919b09c210c48d1451d865a0cac19791730f6613e41b6826d23424664042919b09c2468c8cf8c170e2e1af45ac87350a3a1cdc28f8317062a50ba27cc32f065a09b48d091990f6602148cd84e1234613e48cf8c1709ff1c5c35e8b590e6a14742d044f99ac61eca218d19d252e187c3a08b5284db1ecc196832b065e45cc136882f065a0cbc13691990f6604dc78b8d630f66164c196832f065645cc24684e106b60d9c22483c5068e0c1e326851f0d121a4435d81fd0b5222dc3f784a9060e41ba136c08509c20cb4195832f22e6123423d8ddd09f21ecc1368deb0ce509b6196832b065e45cc3d98621078a11ec6ee8085233613848d1919f0e2e09b45a48b590a3e1cdc57382d30bae28da136c32d06560cbc8b987b30c420f1404284e1091a11ec6ee84f92336468c8cf87172332398472f86c30b3616b41b6845109fe09b428f873725821672136c32f169a2c6c5838a7f0c4e09b451d84310bae4b4c575883916d6149c5a045ad865a0cac197835722e5168628f83408b3b0c5c0b4459b865a0cac1979173078a02148cd84e123461c5c0fe86690b3a16842cd8b4d0a3a2c4a2d0cad30a3a2b022cec32d06560cbc8b98493091a1ecc1b680c908a2022227cc32d065e466c8d1919f0e2e1ecc1959173062a0a1c39b8a7f16b219a458d862108a1138699a811100324a8c3d94149865e0cb40d190ce82234cd4112814908b211d42448481090e0444270820089eb13d45a48acf0b3e281a27ac4f513da166c50144f58b42167456544e1865a0d5c310837122923fdc1d284e089cb139402489470cca252a272c9d50cca2762270c3af1e050f1e1459426878b12343db4225844a04441e34225878e196c1128149010a0cb419584e119de1b241e244e189f20f1a26bc329001110fe1a388d525d50f361bb8200878f0cb4195832f22e617343379130844b0cb4197832b0a7e08941e39173226250e462d85f8878f196c112873f02920214196832b0006116427a912f22ee45ec8be83c70b12165c8ba8c1720c21af434f88d9243a11143c48b170df22d643359400878f0cac19684f5078b5474897422580320cbc195822524260f142cb94cd22610f1632a86af0032) (q (ReplayFast.packedGroup 6 0xe948a8414583c20cbc0cf8da7028a1cfc0b883bf09c20b1c30e83a705b2455c3a0915508f619843ab839f08c50b661d2819e858f067c6d3814502e20b1c3038a2516f62bf2163c17105b20ea400285de83c307840cfc1450ed61cfc16c8171077e1384197832b1c5244f4898819f226e1d043a1913b0906195c23b82c706c20fc420283a70cc20dc438b871d073e44e420f92f92266187c56594a716250e9e51983af14490e7e3738443166d0dc62318b4c86c30cac19791310eae1e62163c40716f61d5c1008a2d0a3e1b9c51d419f833e0b1c203875719c90b1e2e581450e7e184a0a6c0df0299067e1df8025065612e425d82c70c3a067a163c1710b96051439f82d9075200142ef81cd832e186a0cfc4f50b8244ca0a2c3bf028a067c0e685cb06560cbc6349130839b0cac197913109c244f435b9137245e4a5c178848b1aae3fd487a90872159067e29f84e11b4e4a5c23d8d84828b0b640b883bf09c20214194832f06562474520866116c605145a984071d3607745bd92f51b4e44f48988717227219449c3414589c205c4520866116c60b641df832f0656051489e91310e2e44e49cb84e102e229043308b6305b20efc1958145227a1c7438b832f2262009450888d5083e2c3456c8b2107ee167c25583610d2610ba0a2cb6b074e369c0128a11039a13840b88a410cc22d8c3b682d9077e0cb4195839f161a2d1429383f7058e0dc453390b722de38fc1f5850f07de067c38f8871028a4fb2163cb450cc22d8c19681d1135e0b1c55e83bb85da06ca163c2c70a0a34cc3e6937285b30efc042832f06560eec89a4171865e05e41df802502e215bc1e2818105b2049c82942d9874a0b621e2c32f05b20efc04283bba29e0e9624083ba82e30cbc16c83bf010a0e940b883bb229d05c616c83bf074a06040b883bb88ea36120b8c32f02e2414a16cc179077e00942708085065e0cac89a913105b2107c1cf853911aa060482783b91b0a049ca7684bb0b161f84899864509e90b661df832b010a44d40bc80250302413c093856f074d0a4e1df847909720a4c1c5833b065a0cbc195917310a20cac196833911aa0cbc8b984e1010a0f349d48ce105b10a4e23c8339067634c4149830789121f22149c47906720cec69884b906b600942708085065a0cbc149848d078a0eec28f8f172332468c8cd843114160c1c38b919e8863051c867429388f20ce419d8d3109721384042832d065e0efc1e78f172332468424982010f8e14fc80682930862191440f8ba9062e1cec5cb4431810a0ca4218859d0c2511e623c84b70a36080424283bf06ae123a249c32f065a4684042919b09c2468c8cc8735233e305c2cd448f865a0cbc195917326b6120c27f448597be11e4196832f06560efc23ec1eb22e511e643c8357077e0cb4197832b22e64bac2b88593084e13fc23b875688c72d8c3008b06877b0ef48ca44438dce180457c43bda31e1c5c8c843718c020dc2021c621090211d41dd952709d252d2012c043004a0226194808900110ebe27086010c0a290498f8a14837b18841d0856f013f4e7c1a34089877e06f2021c02509c20cbc02180891b4e027c1de83af1ff2124c94b91550e82110c2318f868887010c0448025065e369c04f83bd075e3fe424991550e82138494b848f08fa110c042847910ee0d5a23cc32f1b4e4c2c1008b5310f6187c8a683570b6e11e457783a10ba614645b14479865e147c0cd8b9716c61c5c8a943af8086022422183bd004a369c04f84e108ea12042438489252e40041d7874116a6187c7fd8479211e0d5c2bb836f09d208042ab83a088f33cf4231c1a7036a299a221c085065e453c2448ffc877b138419791570912400a04fc32f22a212247ff408986560cbc89880431fea11e424280250112172c6c287b081130cac856832f2262010c7fa848b2276138489e8137010a0ca494b91370e82068c53381d3268a0222021c04306560cbc04f913108ee120c1de8024887f037c02f43bd86560cbc8988d85087d027e021848d004a11ec71e857b09ad010e012832f0086455404f83bd087f13dc1d043bd865644ec0f0c40506ad027e012832f0656010c89d9155090211d4197915509d20ef2021c02509c202141958043227a45a46d39297013e07842708025065644f4197915708ea13a419584e1227a0cbc8ab848108ea00941decd8507410786195913d026e0d5c195913d1b4e45bc002835b080a0dbc20691610c3e118c5a98afd1166181c8eb924d02e5027e195809f2279010e0458025008607841d783bd093a155429c92f5074d0ef60458043075e126c0f0802509c202142ad856325ea4bf42d7808b06520cac856824b077a160c08683d78372245a1dec32b226a194432f8735227206e438b8a9c875f00946d3809f96520d5a021c02509c20cbc0219297013e45443a0891d25550e9629c83a686e31814533409f813e00941b884f70aee120401284270742066c1ab437198d20092190cb530c0a2c3204fc043026e0cac22c91370e821f7485640898bca0cac89a8005000606049248a41052a0a7c7168d5321e9010e045802509c20cac22c8da70936010c39f86b70a7e1d8c1788d5721ea0a7c5fb4043a5ee0092013c2ed0561009609b8085065a001422c809f004a313c24484871fee4524013841f008620a41d280890b9e) (ReplayFast.packedGroup 6 0xcb419581bd09c253448bf90bf03d631cc88341eb8ede027c1968171065642fc0de84e122fe02148bb8025029245ec38b81eb1416086c2228148843705c404f8145065a0cac960834720c2162409f917483d71cd46f1843d27a506f60a4814505b105c60a48145060d05260b8832d013e0cbc3d9832b22e605140a481bd20de35541b68f1706b646640f58063008600140018e71086205e400f817323ae1e820dec09f065a0cbc3d9832b22e64ecc04f832d065e466419591731e2e086c0c081bd2335086e0218005101a05ca0f5c09f065a0cbc1959173037a027c196832f0f660cac8b98043028a00140a4919903d635541b68f17219e17f43fa91d7262205cc01281791ce107ae04f832d065e05248cc919b0f660cac8b98043000a41bc0c08173100248746ff817126f23c5a0dec085262105c604f832d065e0cac11c9172829309b404fc14506524d741d1408985e21d92021c043011205140f59519068d010e0f5809f065a0cac044821b1e2205c42e881bd20c2052402185ff028a229c16c834122ea00942f841eb843e05220b8c09f065a0cac0a48089028a05c48bb41bd83d6052604f832f06560a4c021409f8112027c33a8149028a022404f8171810a0b6204fc09f2622051404481bd0745027e0a28089060e05c411c8cd3065a0cbc163919906da4df4417809e860f111416c834106da111418342c7811205c411c8cd300860cb419782c723323c5c2188a0285b31114a8a8346858f0cb419791990c3e466a122c1a703463d8211cc025262107ae0448145274d05c6044814502e20d041a1856f04720e8c0f5423986ae05c604480430bfe0514122817106d61f3c11c84450293052402142398cea02220b8c145008617fc044824502e202240a280430bfe102c33a82388527068c8604245868e19dc2c487ce843f11140444171865a0cac0b8808980860cac10f82450112010c2ff8197028a01a41d193110ade171c1ab805d004a1f3c0f185b12405091602182450c06181c57e4245811205141d182450112010c19585cd043e010c2ff9311252e0c82122c043065e09149888487034642c2122c0430656087e0d190ac8113010c19681a3215d010e0cb832d008602248a2821f1f0a0684857421f865a0cac897832f227e0ca49888ceb09c24d7430d8cf700c10226021832f0112454427b8145074102260a2832f0656369c2e587b12261010e0448293043e0224021832f06564614222832b1e2a0cbc8c28145058e19dc12242c7828a487a122c32b231e05141979185048a4b0483382c7232a46441de873505b2176488742d986560514960906705b20cbc8c2883327a6009425c8a0b09d2052c1ba918a85b305141a0832b065e11148c242c7844a23d210fc08900860514197832b058e461494f832b028a0cbc8c2821f06ee13a422294b4858f0224149c1451831091626f94b8843f10dc729408980860cb4197832b22e60224222821b865a0cac1979173028a487c8bd883b22ea4b041a083470cee41841bd83770ae245dc2138425063600948bf8de30e2e42fc09f8a0a8113010c0a2808903d60d02044c1450112229c02181eb865a0cac0b8c32f088a45ca044c043065a0cac7888089028a0e2c8ba855d081605c404284e1004a45dc0f592c120c2052c50189f10ba6175c5058e5713bd05c6196804306563c448ba835b02e207ae196832b065e11f20b8c32d065605141979173243e45ec00192c110664184883814b0996081c3f387eb114208cc2d486bb02e10226196832f065645cc0a28003086e4b04830808906b612e41bc84c5243e20cc8ba917b220e052c26582070fce1fac45082330b5205c635e917d0cae1ad2044c32d065e0cac8b98437028a0cfc2b885930b12109423b84fe80874c440b88043048a07ac0a2802501124e0c1b6937d0b26027e2ee84f48113065c0128171008609140f58145065a0cbc04f8089219e3c5c0a389f113fa27d40d08503112a149c435888d09b1027e01284e102e209140a2832d065e14e410d809f09ea1aa4044919d09fa185428a856f067d027e0a2809e843705c41228145043e027e1b3821b013d087e29c8025028a13d460b8593043e0cfa122c32d065e46d46d39198843715d426b404380860db41228571067a4c6c10d4245888a05141a34043828a0d0c0f581972636164c2c785710ade0514122804302e20cb49488ceb09c200942408c1709ea403c86891a7235613943108615049654a410086b70a322a72122c43706d236e419f404380864c420f5c1eb02e209149888171010a18843224245a69e188433f8145040210f412284e308450916310867f040210f40a2808509c2121ca59882a83d705c40f5832d065e46641ab93110c420db404280251e2e3a6c8cd8de5086241bc0c089de83d705c46d386750bc505c69e38145828a05c43d9832d065e0cac8b98bdf03d60514196832f0f660cac149917283d705140b8832f065a0cac988917282e305c422281eb02e2545c122817083d705c40f58bdf0527188414941eb82e207ac1e4817108f2091619d93d883d705140f5417182e205141968329065644bc87b8ceb22920b1c2448ff7048a0f5c00442c7865a051419581e1a62244ba0b8c329253505160a28cf502e1067e427886c82e30efc197814506564c448984145865e067c6d383bf028a))) (q (ReplayFast.packedGroup 6 0x3ce07680f301e2257c42e426394ea199c1cf40bf8032036404080bf04024da41d388a505e203cc29c83ee817f020c2158081003215fc086810b0aa6169462584bf089a10ec22580bf29d61f6c13e830f13620a5c131900084fb042c08694eb03fa00642bf8231171a0c3406989b1099a0a5c13190231fe248e48094263821a440c89d8837037502fe086810b174a154c00c80d90afe15ec34a86b126560bdc6fe827f0eca0334069825d04624ae427e808b01d253bc30b8c6325fa16644ad827d0a19008600c80d905b6098c1c68021017e08043b180cd040e02046188082840f15fc08684bd0d6a0a0c04d825c817f150c29d80ce8043008406c83c30a82080425e80bf0105008605f857f05b6008435983c304c60e34212829707da081c1eb83c507d611c21ebc3ed017e036410083d701050fb601083c301b203b43ed8200817f00841e180d907ee02fc0768bf3014d02fe01082db07860fdc14b9311003230c42bf86b304c60e34086810b07da408c7f8900b053e2aac5548a6b0696516c55180bf078a13421f6c02105b60f0c1fb8297003230c42bf86b304c60e3406c83eb1b8e08021f5c0190afe04341e2853d01e210a4103850b1a0e446c3ef91b2840f4c4400c810d0a8e42a4879829f155502fe06c857f0aea0fb410040a1821a402c8658241222100861e1826305b6006406c857f021a028418a8281050609fc1f5873908560fdc35881b9011603b407480210402112425084bf087200bc05f87cb040d0fde2a09074814315fc086825f12be028435843eb803203642bf8575062a09fc34787388787098c066838d803204341c6426385b603641e1826307d6080420b83f687df15fc08680a50d6206e41f744178a760bc406a43f78afe04341fb82eb01aa14e405287b887ef1d3c1f7c57f024a51ec1e2808f052e0da21f5c0d900320c3439c844d0786020a131c3c301b203cc10092e505b60fac06c8019061a03cc10083c304c61ce21f5c0f3078641d404143c381b20f0c17e80f301d6080425e83d7898e0db21e1c0d905b60f5c061820107de0f1406c8019061a1ce439d8311061e15fc05a84470786033406782950e220bac1f543ef878a036400c830d0e721cec188830f0afe15d4347904507fa02d41e180cd019e0a546fe83eb85e2133429c86b5052e4e6c9888b9f01ee0da41818cfb0472475c9298f6c87af03641eb8201097a131c05c92ef06d90f5e1878553253a0334067853905d602a21e3c0cd019e37f41e343cd81da006408682b104be03541e3c53901510f162bd9346877f0d5c19081bb1d850b6e16d867b021a042c24c42db821a042c44f801901b21ce416680cd01a614f416d43a189761b3c36c420d8af618542ba85bd13d619c40d240af815e0e8453942078aea16fc2bf86b12522006408682071dd23cbc77c8f131e5a3c7c14f8e16840f0434085820d0fa2081c75181a11d95081e08589ab13ee28144ab89e5141e081c34b8cd0817f158c18e80bf1a210dc62ba85b906e10ef618380cc875f0c4418b82b0874f006408683a585920ac21d0c0af14fa199c58a439f80320434895829f23790e2e67b92ee86f70434355854686f3000c93d4375821a0c6ca88825c84730434683911b047229621b8c40322bd0db62bf810d09921ac40dc82970186053a039c0190afe1d9403989b106d70a0c4af407381b21324a4b807304010da62388fe086cf1f4c01d436193ee25b400e8ac2867f1184100433d8afe1ae4629808e86770c6c35c432f83423aa2196ca8513ce167c54a432b803204347748ef91e5e3b148438f28865348cc4b04321821a3afc7708ebf28aa3af218dc30705d6257a183c019021a0c3c18a82b085b32804507860113e50b1e296834b12fe22242394293827e2402136c10d282206e2124c06105e6128a11cc1a3236108960019210843f15fc2ba943a811f023c22f896c829305243038122843709147d240218af606d40108df4842f1adc05141eb821a18c20f0c019053e407a0dec0191f363eec7d58f431ed20a7c66141bb9d6e2a220bbc5750b720434085802b02c6100c3e58ef882932cc41a58ad68247293c52a834b149504461a5854b082d027e08685470372341c2908a92810b15ec30d830280870d7c65c85fc804b000c8e14005806e05da001c09f00060cb40dd8179065644bc0a4800521ee06f404284e1004a121c8a1914b2292060482893d1228e048c0938717042e0f1c2c594050a3a4502002c09f00060cb48578043000a027c001832d02224ab41218241229207847fb4111813e000c1968149053e452c0888dca837706ec0de41e1865a027c19580030c1e44ba0dec32d013e0cac00181e083770014021817310064714196809f0656000c8978149090e12248a48ff7049242ba0b8cd2921ed051607682008007052422281710292027c0a2832d06564b0483081bd106602148bb81bb0086001400181811a1205ca0ddc149037a197c021800503fa07e414a8177029206f49e98833010a197c0fc81bb052a4ef41198171013e0cb41959177099a116410f917f03d645f44018807104623dc35288ab0d761a348bd41bd843e06f4042821a843f05c40a482250f75086e0b8809f065a0cac8bb9107028a4b04830821b013e0cb4195817122f6081c0018d8922fd086ea92814883d705c40a4809f0086) (q (ReplayFast.packedGroup 6 0x279a011c1a10245008606c807100ea01cc05f8021015202f40a2402180e6008c03880d90af603040618201004206d4a77809f0a860be430981d702f9027e011802129de06d406c807300e2030c100857b0192184c11e9368804303640398071018608041e280bf00ea4c44011857f0af6027c067853b09da1ae430d80210a8e2bcc52a947d1395008605f857f00ea036403980710186080404f80cf0a761ae42bd861b09da03f4a478663078a4c440118085099a4da40dd8021019635942e8864707c603dc0de824304e9032e4c5897d048609042b4409f81b201cc03880c304024da41e280c1017e01d49888023003215fc2bd80cb0a8603cc426842912c6021415980fd291e198c0a78547038a008404f86e70a0a25c4392898b11f64b2c105409f80ea4c442bf84290a8e0f1405f8a93013e067612182412021008605f802300422a6c0ce8a60838b02fc0118a9f14ca067612182410d59053e03a8021165a26745988b230dce25c207ec3c5017e01d49888023052e03dc1b4816f04720dec0ce8f6c819300640868417264d02fe038828306ea01c405a807380ea01c42bf8073017e525c35886b505ee0daa05fc0d9019202fc05c8070819301c406c90d90376032403a8073094e03cc1e38086819301d403984a7004601c400c80d9021a130c10080f326d202a40dd82eb00fa0ac4057c2cb007501ce03a807101b201cc26182010406130c94e830726d101ce03a8071003204340e281b9292e02bc94e80c90aa6053c4d08297071601ca057c5750afe008403881c5292e1a2408681b900ea042c187830705120a3407e80af052e3cd484a839f28a643c20e2c07500e203640e284c70402080e07682030151071603880d9038a0c4418b831d079a43620e2c57525d6008c038802101b215fc085928300fa098c0e284c9291e080434880ed078d098e03a80230af641f410fc0190af603b4075826a840f00642bd86170c2633dc1b141c58aea16fc03a802300e200640da86490f1e0dc467b809b052d01d603880d900e9008e03880d9004601d625e8ac70401008e03880d9262201d4263820101e251e4030802303aa028466d8363094e39441e380cd010e0b2c451804081430ef494e407580e2036403a80a1099202fa050c07500e215fc08680a10d6a1ac414182f70db60972050c1c5014203bc03040a1838a0bcc17d80a0838b01d403880fd01420a0c2ac826c81430a5c05040fd803233dc7a887628143008466d80a100ea01c42bf857501fa2aac59581c500fe1a245888665073d0716595857f0aea1a2c13140fd99b601d403880d90a9202fe9b4820081434c445828b2d15a22a6c0508b5680eb01d405f80e081430d2c34d80a080eb01d4038801901b2018417780f1040203f41038cf681fb0c1c2bf86b10dfa336c1b640e183760eea05fc075003215fc2bd810d017e0c6c35a80e10c360bb415882cb05ae15fc03a80bf06361ad4070830700e2016c317836d27ce4a72070c01919ee2f1406740bf80ea01c406c857f01d24efc1b180cf0d6214ec86c407583760c1c02280710042006406c810d09920804291837d01e21bd403082ed09461844a4382b10bfe0acc165807506361bf40458695017e1db407e81c5015a29b44e08ad713d6038450f41c59616271453889f301c2288a07ec9cb166229d451389f701c303f407082e904e607146f640bf960a2b4459680ad894a0b1a03ac07119b64f9ca4b407181b202fc1c680710dea01d41be833e80eb02fc06c8075097602b41008541019d01d610f9311017e01c437a857b071a01d430b9189021606ec0b0827d01b20bc417782eb07860f8c052808f04021b5c80d421f874e0e320ddc019021a0eba038c0bf01b20cfc038802f06ae0e3405f91890aea15ec2a9821f0dfa1b84a3d85bd065208f41c487cb06422a244978a4500960a147558eb5025e06ea194c38d017e462410f86fd28f60f14038802f06ae036408680f1019e02b4276808f077e0da41b0872d0651087e1c680bf231203642bf80f3043e01841be82ed019e128c30880ad014a0cea10fc0bf231203cc52483c500e200bc1c682950032087c11e83890f961a147568eb91d5e0b0626a8322843f02fc8c480f300e20e342ba85bd1d920e9c038802f071a0c44175807d03d21c8a038c38d017e0364262820100e20ce42d8837d043e1b3405f918905820e321bec57b01e2018417680cf1b52128a10fc37d01b202fc2628201071a462437e947b00e20e1436f821f09360ce42d883c3074f0e9c04043c3871a15ec17882ef05da186c1f183d70a890df605f80d9098a08045639310867303642628201231251dc370407181b202fc2628201071a4624010857f005201c437086e328ea03cc5db833905e20bac3a786b8867300642bf8575021a0ac41d382cb0d220ce4020407181b202fc2628201071a15ec0d585b106fa0f0c078806100e20bb40678da903650f0e05f85b101b2131410083c5071a00642bd810d07860ac417882ef05d60bb430983e3019e0f5e1e2830328f602fc06c857f099a02b427681bd0d72023c13a945d01ed0f0e01080d90aea15ec16585f51c0d0e3606980bf01b2033429e833e815b14e405642db82163d5c1508f4f1e9a0f7c527427d817e462406c866301061304100827d010103ce52494750afe03ca13ecb8d26d1) (ReplayFast.packedGroup 6 0x1cc2ba802106fe16f409b85b90356065ca3380230ac6155400c802b015602541f181a700ca1d843b284350d9a0c340a0830b26d902560cb802100e6519c0bd80230aaa0064042868501be525402581e1012a0a7c877404b9552012c4984095832e0084039946702f6090404a4085832e0084039946702f6008c00c84db1ed23eec120829f0f0204ca039c1970af601cc052861701090296010810b0816103c36e802b051a19ca042c0730042042c0428405081200ac016828d0d820582042c07300420214050c07900410216208837700d101ce0018197004600842bd810b02c601cc05080a5010a103420283a3017e1a140f482a10436136c4f78a0113e6002c1c986051ed21ddc0bd40bf80420214206819700e6029405080230ac6155407c8c53061e0f8c94e80e6810b065c03980a50142042c0b180230042158c2aa808508121f2c94e9497061e03e43c74085832e01cc05280a10216058c2ba857b07460d0c04240a58142042c0b180230042158c2aa85750816103c20387cb06864a7418780f9017d02860858163004600842b1857b0c2e186c205840f18a602843e54073832e00842bd810d0fa201cc05886170816101c05240b18046006475a8eed1e661f7c76340a58aea0d0c1978ee280e7069c1424023804211ac0114017802e249a011c0230042158c1f885810aea15ec0858073014a02c4206840906860e8c05980f7277e0f8c03c8163034a456c10680750dd226044f78a0113e6283c20184b3020214443b8853305ce46243708695261903de0588073004606d42978249014502ce010840d0aea042c2de85b903be462403c815e816301cc052802300420fc400c857b021a02c49fc81b507c600ec0738599016610141b7837f07460c0c07b80fd0d0a005c0758937124e24ac4a7891f128620940df853305ce09e4463928d25960acc3a682b1053224c207ec00302163d5c75a8fa50016364a00bc017149e2784a358f1507c23c7200bc04b12d227cc00b81a11dd903de011803b019603ce1028080816715d401580b30b79039e0da810b01ce00ac0b181a50f96249c4f9870d00963ad2073c87d0041032e010810b061e0c4497394dd02c10296010855500321d9417e80a481931e743e54073804215ec309861705f6029403980e9056a2622039c019004215542bd86130c2e008c2ba810b080a10249fc802b260616f43e580c9014e08cc5be840302ee01cc774831f1e5d032600180210812008c20293f9021615ec30b802b26061f2c2ba85bd0c260bec086801929de0ac46a28555297a1aa420181771d623b5c7748f2f053e48dc08b8a1c814b008c00c82170149008e05a8022810b01a403ac1b50aea16f41ab8a4f14b6292c4f0859f00e31f0c03891a707c2462a038c3e907ce45d2011c0230042155400c80d90af601c403a8407074602142458372810b15ec0108407081e016c20585631abe155400c80850c6e18fc1358687007d021602d8575068600640da92970d0a3e342bd83a306ae06d41818575068605bc0348a4f259e090c7c74075804600840738075076a032a03ac08500ea06d4011802101ce102434285630aaa03cc06a8d85019103ce0da80210aaa006404483e31f19039e011857b0746032e06780c9810a01d40da80210ac601c46af80230aaa006406c857f0aea13f420f848b26e24a5c1f180c90d0a3e32064c0210aea103415f91890b5618bc2de408580e2008c0108555003203642bd86130c2e0bec3b1848b010a4fe420483a306e502162bd86130c2e0bec0424071804600842aa801901b215fc2ba857b262202a414180712a42101420583a30192184c30b8b7d214e0b140dd838701aa510427e40c98042102c202840d2a420a0c2aa80190afe043408580c9250614c41888e4f04bd0326988857b074606d434282db0042155400c80c903d20ffc2b38b7d07c50326342802107e21c3449389f3136627dc0e0852d05bd01c604f8070817f016c0f480690e19027e235802080e3008c054857b00e2081c30b825b00ea02166a285e7007501d6010806f27f101ce20193110ece51347cb40718006008c0548283046600842aa8019021609240da81ff04b61d941f180711ed23d5c1ff938a80e315d4342862f0b7a0f2c0d289e08047008400c80df01d2026c075809d262202d4039831d08da01d467b8207036a0f8c038808521da3ee40119192810b15d414b85ab0b7a18bc1b34071836a4c4401080190af610141d18085052e523c29885a300e23da486390ef21aa1d1486d40858af6008420283a306b643b47dc91932362068401983e11d0d01d60108555003215fc2bd86b90eca0ad430b8d45007501ce04e80eb013603a40108555003215fc2bd81b100e61ae43b282b50a4a185a039c0eb01d206c405a810b25060274988809b0042006467b821f00e201cc7b68f691ede3d7c3a083e31616102c0a4407381d2026c04e80b502164a0c07581b1003233dc10f8071262201cc01990ed1dda431c8198297001602dca47817d0b4608b486d808708ca10ac073407180e201cc03a81a114ca512c522407582163cc44cc909280e74c44010857b07c605bc0d3840b080e29945278a5502460e8c1f3869d22f901c698880210af601c41f1816f0816101c1d1808504863e740d1812280e304340858eb51f723d5c7be813d0486))))) (q (q (q (ReplayFast.packedGroup 6 0x98a001c00302d909f6001841a822f000c08b427b80061b2a13cc00323cd09d6001903084e7000c275426f8006470200bc017085909b600191d484d7000c6dd426380064762124c01704f5091e0019376847b005c18c4239802e4aea11bc01726fd087e00b92128437000c73c421780064792107c003191908360018d3e8417005c11b4207800620f2101c017256907fe00b88dc83eb005ca0b41eb80061dea0f4c0030efd07860018782839f000c9a441c58006474a0e1c0030ad907060019278837f000c93340078006001a0dec003241d06ee0019226836f005c2c141a583460f7c0ad419f9be633f20bdc6bb0cd905de0018d2082df13348174169806e06046ed91c7247d058e3a8944e82b722f4306414f802e0cc42c78bea8293483401041458006356a04ac003115a1fbc09e800b012a31dc08e4141a4aa1ffa09cc00308ca188a091c3df0006068c01b91d90efa1bb40db410b8346042a086c0371cfd042e09a83df1b221fd2081c1fd2a590406121809081ff0d6c9f340d98752036207ec13f013d03de121809e81cf07f425a40e186be4a1206cc1790475035e001813d115a027c3f78233095207f4a1040cb80064cca064c003115902fe232835f100a4f12059c233013d02c603b815b005102962328419273a21cc1ad91c51cda4f8a047c6bb011d028618a92a8813f000c9c5409580064942004c017001102460018b5e811f47748e28351197604ca042c003183901d61bf820080e7000c9164071800647ea033c0031891019600b92e2809b000c8e6404ba66e513c35d923a8087000c232878a8047005c95540218006301200dc3df0346010a00cd2a3002f042c2bd802107e215542b180230036003c0338405080e10241ab802b005a0a3400b8019008a017402d807103a604e40b085ff0c264cdc2cc843500ca24043168933126e24ec47c88c6803300842aa80670ac60f4c026801b0042019c2028409005a042c731803a802f006c0108067080a10240168407002e006406c85d100e2013439d804b03a607649b1404b81b2174400c8071009a1cec00d802100ce1014204802b005a0a3420380170af6042c0be819500964d8a026c01b0042019c2028409005600b4146810b061a0c5ca7781610b320132038c01b0042019c20284090056008c2b1802d051a0d5c203800f0aaa006406c857b0216011402e805b03a60be409c816102fa17fc3098599167e0acca5e84350d9a019439a8771120224cc49b8949124224ec28980ff01ae1f5c2a74067807a028400d4065803600841bf8599001e0fc45648afb164e25fc0cf8364809b0084203857b0c2e102400b892b14b6006c00780230aaa006407c87650d0a0f8c480404b8ac206d200dc02108d6006c01085750af6185c025816903a64b9c8c48b3f1b7a16e2025c57b0036184c30b82fb0042012c03788d2809700640108555003615ec30b8613297a008c2b1857f00964a74a4b830705120a0c35a80210aaa006406c9357010e32a4069404b8af6006c309861705f6008c010855500962f2c0f58d45009a01944ab879d0cf101362bd86170042184c17d8d450191012e010804b009a0196010887d0af6006c3098017004600642ba85bd08023b340328f2f18e63ba2032c357004600842b18555003207d4032843516fa25cc54a8091164d01961ab80230042158c2aa801903ea167c21a8b7d12ce2a140488ac2809b008400d80450af6184c2ff80230ac615541f88a01124e073c026890100ce1ebc940803d080a0d5c2018309086a27da026c021009721f43e5401b804215d400d809f009616f42068405009a06d4032805a809b15ec010801b0aea027c02585bd080a0e8c20683b1012a029400b80230ac6155400c89e100ba51ac18180b107c601343b0843516fa1a1419e8ea08097027c00d80950b3200840e1804b081a02fa025c01714b6008c01085550032032c495805d01f21d944db868507c63654532401b802e00842ba857b0216058c025840b081e101c1ab8343074601cc527892b13c2292c02e801b135601c2039c021081e06d418280ef00b5012e0858163002e008c01085630aaa0064086804b00e60694386892713e628040da80e11bd2011402d80ef13d2283c1fa888105ba0c746a789dd253a279c12382b712ae27bc137840502061f2c2198efc80e7042c0b180170042155400c80730e1a37a416c40738096042c0b180230042158c2aa80190afe04340f48401009a0fd46f4831d1a9e4a74039840506ae1f2c1958ecd08060cb437086e3048203947658fcd11d101ce02681b500cb19f41fa404d8046083c1f1404b8216058c00b80210af6103420483a300de01d200bc021032e005c037805c802f065c01180210aaa0064039946702f6019404a808f01620294042804d0166103400b8685027a5254877829f009502ce04a80230042155405980bf0d0a032c07c40bf804215d420781df0b72462497340b3804215d42de840f0f95005e01180210aaa15ec20684050d0a0e8c07c80cb002d0216039808f00ca065c010946705420ffc04240a58f7a0082047c07300ca02540cb802128ce008c2aa8019034e136c05283e318a61d843b2830f06220bdc973808f0d520ec2052c197004201cca3385750816101c1a18068812b008c0108563253a525c14683b080cb008423580730166) (q (ReplayFast.packedGroup 6 0x3487f910327f21d443848d610f0a08fc6a786d30626080a1bbc30321ed0cfe18190f480eb008c03a8377067e05da1bec0b928790c8607480cd277e0a540cb832102610dee03290f486ef3c0c01b80651cfe3c021abc06522110d3613b88130a010cfe09e800280eb37bc03a432b88b208cc065c3df034634b203ac06700ea008c06590f6865313cc07880ce863f008c89740cb80d6032c9fc8ff686072eb432e8db306c201ac27384f304ee00ec01e8201040a0c0a03ad33104662eb40fe807500cd0c0e20293e680eb39ec09b8db306c24f9c27384f300e90a5e9988bad04fe5402132c1bf052d08f604a8f0a81ff04dc07f423b88ca119c80041e786ae0cf20b1c55f060608ea04bc45900e70d6c03940678046019c11e831f0032000404b8f89025b04fc055c11706f2073c04f81e702d648746da40a5832e0de204bc00b1d5201947c181ff1f0e00040048265014a3cf4120846711e202ac04b9275004102960328f8303fe3e1c05a8c45010210ac0fe80a51f1e058c7c5818101920704042879105b204b40b942659f063e147c68069036a099218fc11304790afe032913682270684089428580ca44ba047c4650486070404782dc847b006411e426587be294211ec02305d237bc7c24239851e1aca10dc5c5047105fe2ff83e9036a29420a6c0d3019a042426682f9248e1bec3da4109810e0d340694073a7c641fc67e40678046019c03980191ee243dc03290f507c21f5408484cd01a6033c14a814c80e7019c998823306ce03f40058019055e4cc47c480731d510476032913a816309dc13240739b6602c406684f325c1019e039811d00ce05fc7bd8f79027e0cea0bfc32b00e60474033802304de4452033cbad03fa0d9c0338023175a07f49988fa11f5e05fc00681a31f663ec409dc75127ad0476039823d027604740ff8f76823b104c7bc813f039e487408e811b03fa05e410d8e13008209f6043808107a2113a10dd2c507a23dc209dc23d00e604ec13e81ff223904ee1958285047a086c03986550276053c87d42bd857a0a6209dc5d10276449215ec3a925a10a1610d823d00e60cac89381a900ca442a11ec07304364cc41198bad03fa54b414282bd006e08f473f8f96847b343411e42bd975a4cc411981fd057a019e09f8066857b02447d84285a66208cc433421b80e6008c10d8f750656445210dc023175a4cc40fe8233043654b47d093f300664d7c3fc421ba66208cc5d681fd2a5a01948ba42038b9219543a8915d065d03661f080350c6a16140d084ad1006215c0b980d9189901ce6f7807283530afc3e2417f857a06046844073804601cc7ba933102fe19740d4417f846602447d2407380e6008c101859902fe0cfc88b90430c6a333c2af85650c6a17246a281b116da074c18e84b129ee49620bfc17f2231080e998823300660a149f94073804601cc7ba8f930cba2eb4998820303fa08cc7d18181023e1f9c8e2871b1f4a06a62e481f51f0901ce039802306ce1664194904280e7008c03981a90357019488341a98cba06a42e481f5047a44ba0d4d179040600cc18f821a80e7008c03991070bfe00cc0d581a880e74cc4119803300e50ce61ef877c828b002c09e81bf067205121bac46f1b8109ae1ad826a835306a477a43718b920dbe3a8861a86d711649da413b87ce04ea1a3c32f052a0b649524343a4964c621a0d2170efa070466b83f307ba4774284854d06a2116c96a411386860de2084c3e103420424817811310ae4714a15432f8ea219542e48e9f0e16146439e414b8cba16340a541cd8466073409a42e18f26070a13dc13f0fda1fe4197811c84f343fc87d813f05b105ee0bd8784826706fc3fc81328163197405a93ab01621a0a10dc341235d04ce09f8132842f1ff40fc413382660d1c13c4207846607f473d42038666080a0d4c1a92231012e46f804a83c33ff41b5916282ff086c1f481810277068c019821b03c2081c13d81e9042e01cc0bf82e1118a04ec3d38d150c662cca1b6c459287904560428115013d0d4e121835286d7068c1b540e7975a039c998436b8482119c69641e1806606843d481e086d3051c1bc42978ff2068c14b824686cf19741b2c1c10192471441f43638ff220243a443618702030c5d042ab8cba0aaa197c1fd065e48aa081c23302050d5e089804c868f07f41974345899a39621a1c11305310d060d08b70867f060414c433d83460de219dc1811b3e073a19cc7f903fa04cc197c2330ef10cb60d18274865704fc13d41a9801604f414281a88653060410d42998532346a190d1c70009052e39580dd2a5647a200fc1c3108e073c44c921d0f3e002c0a5835f24da007c40581071c810c7e0df8808804b090c012431b806a0f8418d414188ce050218dc59308aa358c1a3835b075238d218cc6350be90c2e80487fe861311a438c430787a2204c01f430589aa20c2181c179032e0722101c65d0405045e06481770f22045c0ba42ef834e098a174c20701910b9e11981bc85bf0a7c13142dd868a070216dc233010908de1988593046d0b668e287510b92073409842d78c960d02163c1a3058b0f7c1ec42bfa3ba0702073c23301cd0ade0c082b58c4a0322159c3df034a215c81742a187be39ba14cc79101910a5e14a91f6850b06fc3fc415b87be068c0ad81c083d706040f5416d8346) (ReplayFast.packedGroup 6 0x3744064833905de1eb4281805487b3020c9a8808687af125c35a40a1832a38b405043cf863a1b1a1e6c07703a200ea1e5d1350c1644da1e3c177078b002c78043bb89ce0eea1e1c2270e510f060058f04877f006481d43bda2b2440a1ddc31301a50ed62be80088763002c7814085837a070c0428295248607f408442dd88ca375c042866905b90e9e7fb8fff25da40021d1c01120c502be03580d3015e05f21cfc0870a2a4e3a181c06b0606016c1cbc0f109f90e4e28b803c870f0ac416480a08693145c020432b88ce4cf2150d2c3026905fe033902c802307fc00c90590032414c008801902fe0dea10dc813210105fe1508fc280230064008817f04350ace528800882ff409c0d182b31e9605fc00442b3816a03a4a1e832b2a3505be8fe816f10d108b611680808437004401180b50012020c81581a3043605fc7a7421b816a03a4891943d1d12033c1b1875680230064008905883d30e14294401180320dec008803707be414c7e184671c962e044378843099a0ea48eb80411daa034a008c0191d9e0dec1598f4b034e409c0bf801b03d2086c1c3865d0021086e82983df20760b145cd923d20ae397482e821b20bd07a61598f4b006e1e3400381e91012217c3d3834885673b3c07490270346006c82a82c51cba033c26682b2871b135436243879d9e417c7a583e90066069c1c38659204e0044132438b84661d2a1c3c38716e641721c3d05308ca41721b1c40927f1032e237824b019500461f481a310820d8c42487ab069e0044599437fa902216a0c1c73f1a49051e2378182817f051c05f437b80460064828435f86be13ba1bbc0c90cb221021bac5c707820e8a1b0c02320550d76031803e86af0f3c2104349806e233c1f381a72696494a1a3c379254e0a6219fc11502ed0c860d082de860f090c5d3427b848209ea181c51722450aee40e82ba853748a426e8fd6850b41dc838903f29d23b4a0c1c741030509ee9118179239109e60ef8e3084d7417c0058f0e84a3090c10bc09f18ea0212106d413204d0456121811483cf0a7c0dd41ab8ff220246c7416982525064095414b844638220a2d50b0255015614d87e300a904ce32988e2802f195400b412d8cb212ba086c30f07f9040e25f83f8816717145b640ab83a61bfa04cc65904a10036087800c80eb15547064067801a0064829404d855e197410b400d80ce003402681ff0205019e03a80ab00cd023e060802a80eb07fc011800d1bde023a033c1ff00ce003400c90f880cf01d404c943f00ce1974006804d004602cc000800b020604fc04782a5021a3c143b78f2506ea3c9c155825102fa01b41838f2102d206041a38f22821b019c006804d020601ac5d69331007607f411981791b6a49ac915410380324532059c04d001a040c011810d233101d60ff8075001a0d5a03ad43f001a019403a409983fe003402680670046026488e91131fd204fc1904099801a026400c8ff8813300340338099006e051400c814b1e0902660068023011f006489f4075803244c2006c019011e003402680670046026403a80b3015704fc00080aa8167002c000820d1e0d01d6005800122823c0c09f81e7228a02cc7fb824108ce39ac3fc87f7248601d2059c349016a2e841ad8e69229250d41c18bb71ccd0266000812d0355023e6f78133259204fc001400d80320034026809901660dec87d8467027e023c87d813f013e0704125826a8167039c04cc00d01660134033813304f2119c04c800100163c1c6d99123099a0ea445a409984f2119c0998067266208cc01b81bf29ea1fe4472813511fe026213cc04d035701948994133809a008c8a0400d8032019c0068133035604fc1908fe284d709e488141ab801a013487d4133801a039e01190f6801b00340738133016704fc0599330829701ac32e814a826701340338ffb2662386414b823322be456c23280ca82072eb4081933081cf003401181331fee1974033802301ce002c781806b029702d49d5802918ca1a0a073c0230296039c781414b84f6211c02680670046052c70c914882973b9c1ad8ba127ce02ec632816082670134011900f026638648d5413382960134011806702660a5c8d34133867a03fc942400d803204cc1bd8065001a38647fa400d80460a14005800c82670064099414b809a008c0738f18826706ac1bd8065006e01340999132801b0194026806722663fd489d8f01027e003405a913502962e8413591388357019c01181ab055e019406680e920090afe0f38176823b05746e1411787be2e6a026c1ff0099023e0d183df24ad01d61ae933e809b0064011807500160c0c0268f051e06002c00081e7023a045c0108f0b07520a549208041007a04240a681db0abe38b2026c30300ea00040338023009a083489f404d809a008c033807506060004047820da2460ea408ec11708ba485a047c0090afa15e4686800106c201ac891832900760ea41e98179228608340f3808f022e1c548a2879b22910136011806700ea0c0c004806500020a141b0806b22460ca401d83d302f244d4026800d057e04749fc87511fea1c24120823f10320a54101430380ea002c000806700460c0c7818ef11b6619745d682a504ee1334109817d00da0e5c01e43038046019c1bb8065067e00241b0806b0606448c194803b07520f4c0bc90fd2852))) (q (ReplayFast.packedGroup 6 0x4dc094812703fa088c623875505b62ada0acc0050caa027c119816902b2061c0a8415996aa19540ac812b0452060a0acc65502b2311a0b4c09f04660de4064881d05fe071c14a81ed03fa04a40b48087010202dc95741c78042490406984cd19ae1074215845929ae020a0c1c17d02b31d5455b415384662ada08bc1c106f20b640344005800a054c08b4013a27e004c8a74153a6b2054c117814b06261b6c0ac814b2551055e8b69149058e459a08bc00524ba064400280190276045c19a820b26b204dc92e817917de03dc19e8fb8822f0064002813b0b16045c190413ba6b2054c0ac822f0c9e052c2c581c70d9a055c22687850e5e1d440be86b304b6072c68c8324822f00149ac813724ba05e400c811702762fbca814117800a4d640ac8153026e49740bc822f0296162c00c815717de045c7c241578c9e071c366844d0e5e05f43aa823f0d660b8c0f44025804a3e0a055c58b02ae0512002c0050156060a0a1c14b0b16050c3ac818f024e04ac0a9950a81570064055814b0b1609440f0c0712a024002055c14b0b161d440a180aa8307162c00c8183031306841a341838ea2513c0a5858b015705140558157a98618f41894143828634da0a2c7510caa17243fe8203025502ae0a5858b05da055c055894d024d050e0a5858b035e06b40c78144800b0c6c002814282df00dc6c7415b899a4c820a1c019226e0c7c0d1858b003209ec7fa80e9283a050a080c019034609ec7fa803706a605b2002c31b0b16056c080801902de45448aa81a3048604d43fc87f523fa475c0028023227d00160d183df01960624002416f8032008c0b7825122d905be00c81a324420a541ab83df006e09ec5cd81ab02de4002080c01903064544080915483070064011818322d645b412182dc8307162c0f0415b8636056c2c5821f0032060c89f9151034a0f7c0d1880310ae001413d8189a05e0a5484841838032060c0c492871ffd062600c858b043e060c8a28037029603a40c4823319b61164248847f2642133427388b504020ea43208191257d062691181790312063c8e483130eaa096c16b41838b16087c0d19221052a0d5c0d283df006e200c42b902f1b1e13343fa81831a090d5e910829500321b6c9438ff686a703a4a0e415b8b16087c00c8351227e056c8a84351803207848a2803703824b2410b807123ba08cc7ff93bf01d2336ca8d819708b23c2c1bc801506a1078600c9221052a1b6c0d1835307be0b140f0435380e23fda18dd33506350d1e1288f8e804b009489d433987ce44da08bc0691f1a3e1c08b8f8e8637162c00c83390636162c0e093b1034a3e3219cc58b03423e12190c0c903420aec7ce431b81921e440e091c5006e4ec46c78f9a85ff068c94a42ef8792534a170c187188e0c4c07580cc85af065c17f42bd810614dc04342b3838247146218284853b00dc0b6429b8066044c0bb429989aa4812124c197035e06b40be8ab9026e0de211bd10b1de6190c88741a183420d1a0fac3150775073632783c2837b079414d419f8aba0d5a0abd40b0297055c0a5417b8a2e053e01184fc82230fec08840038002000a099c037038647f438b88ab242e40bc377829d075a0f74448407589aa00dc06480210f2223dc379404d809a0ce2033c55100e901360ff804d07ee019c02680652051019e0268065004641840d0806720ce06d41f382b280cf0134032817b00ce40f48278133004a41aa099c3310b92008c83081a1006a19540fa8727029e098c22e813282f70d9c0334133a42e335c1d4842b05ad019e1bd804d00ce0194836406789aa00d415e9216809b07fc026817b205a019c816819f026641020cfd053210a164c0cf906f0f2620240d08586833f164c00882490e62420a0bdc19f037a05ec02690270022172411b81a9206d06f60bd819f16de40e20cfc36102f701341bd817b06360bba0bdc04d06f605ec00881bd033e172411b84cd1d3e0abc81d41bd809a0dec0bd8011033e133474f8295061636340de419f8ea2172401a83e1073a3a5c42b8459238a07346b0417b82f62dbc099904c82f70e3c14c413b8c9e1d44366813b0d6503667098e15033d01360ff801920a60064813801905c20dec0bd82ef002217243a8804d01b20c82026c04d207505ee1bd83e100320d4c1bd82e1003200d41f080110efa0c2c20a817b20b50d4e82d835320b90c8600881c303820c2c42382d908b2041c09b878506b617ac2ee802e82f700846b688af106a11640bd42e18642409c170802305310c8617081ff064240b41fe908486430b841b28299207240d4815829f07c213541bf902e853300cc0e183210f5647f483c81a105320f849978b3302f20ea41ae43658022172c33742e183fe0d94170837708060fd481d4377a05a0ddc82042e186ca0b8420183f5209a2dbc81f43f58cb20324932879107ea1d2481543f581921e4493283e1006a25643a4903885c307fc816840305c10d96011836503fe10041fa905286cb07fc1b2902d07fe40da1b2c36508070e3c1bd436583fe10041ff82e1a08241bc170857106c91006841907716de425a1ffc1a906f50ff6019832087f3065c2af43f780ca418a1fac1a920a10fc61f391ec87df01dc01d43ed874e400a1f5c53d01f10f8e29e84fc867300647a542ef83524172084c295021101560d383e10066) (q (ReplayFast.packedGroup 6 0x404829904f20a2043c6a5825927720b24038812180d6026608b88270176026208bc1af0b7502660be81ad271901c60029051020202649dc82951a960b2412c80050202196482f882709aa0a2442280b920b60c8c136806d00de415c0be815f070a4964038410f800a414c7e180050282417c04cc2ab0ea21724152809902fa06b430d4109812a3c0a083cf0302463c3a080c011209d03fe1798e0a81cf0f7c0d1803701ce200c42b81c917460e6207bc06b28f1039e8e291dd069e03fc09840dd80d64fe2068c26522dd030e26a803703860084091948312b2490c47b83f307ba1c6444b846510ca04cc1d940bf81de016204fc2ed00e5025e8a49145028e452a039c17d188e0542038c2570ebe2ada012c2a903f500160ff8004802f0f8419c40058046005c0688005002e49742ca803f02f208bc012803701921e44039402580e2005c2ca802480e301c400b407382ea0a540438055019a114c1f14071845e1654002803f010e0d1402a40179a1a005a012d113007e00140128071201a1b6c15882ed277d01569c280d2807f08a40c6812a802f030c01b8019000a039c04b8055032231ac6a18b5b03fa087401f90f9053e0b7c00b924f22a201cc9f08166807f2d6c01b810f013e0684a418f7107520d64930803e813f135401b829f03da099c40d881723fa475c9448299205e161c37883f30332061202ac0370032043c0e281cf23ae226444d80bf22a638cc71b914d229e1c5c08390f9043a0154094812b22aa04dc0bc84cf21ae027c0ba8629041102fe00c81c3248607148eb8021034200dc26a9483017e08740958179021205d205fc3a901ee02fc1118ed10251025e07380c3006e0064002810101ba453c0c88c6b0452019400491310af2384c40787390c6a17ec8a883a9012d037600c915303423e1c08390f9043a03740954107803206847c3829f00e209b40ad8ff88203039c0618037020206445cc94828203030c0738101043a33e46c541018186039c26a814b006e00640d081c50042520c1d480bf01ef4404a6a9164817f02fc87e8f7104da0a54066804101de311a073c019000a032493280f701ce441207bc21d025204ac425812081cf001400c81a11f22032440e807120061b6c0748009052a033c0f681fd073d030e00c80052296039c63581490185039e00c80052296451c8a181a101923e1440e80c3025204ac0bc820f0752020406e81872246538a06ec0870102052c99d8c4701de4aa405c84570a2a033a061c1fd043a05c205fc29f290102ae1a18308812f300c0d5400583fe37ec0024017853a44fa002c019002e001487c407383224202021c17d0626006e07780cc802f019406e80170cba08743f9829501921e4493281f7046600dc0ba81791d15005e06e8005003243d403980970b2202ac87d801b21fe030c88180172202010c05f823304963bc44168fe28187001400c90fb0b22171406481c124ca22841af8ef116aa09241b8401b806e006400d83df035639bc77888471fc602d41b691d08157164401b8019028643fc1ef81ab108e47f4725839d02b63f8a04bcd0d000a006487e8037012e03240e092650f22363c87f83bd0b92228400c90fb21ea0b641af81371de239cc9f380c3286a0e0a04bc005003243f41de814b000a006487a813b0382069487f8249015501ce00280dd003243d47b883e100e6162c737809700263f8a06ec00501b901cea97801900e5037600c8dfb01cd025e3ea8ef106d243ea039c1a11ee1015610e812c804b06847cf400586aa0012009c1c1238a070c423830b012e041a002c0130b22001400c8025019201c40d0881d03fa006415d81ed20020d4c7c74025825204ac09b817917de015200bc5910c9e4d64117872b01ba4d4c22681550601001632a80130b22001400c8025045e088c00b8137024e063c3aa8153042d00960098591003204a409b80168027004c9ac813724ba05e42ca801917de009402ac0f71f1e01c41bc9409200100969ac81370b2a006400bc1c100e20de419e811705b2065c9df8ffe8027004c0028017003244c48999139227600941f281bb06a63fd2009c005002e01542e48073004617fc00c810100264552080c0c9103a0704411810f0202090c15d93dd08ca43a46eb86811ce90406686801900e207848008091844602dc0404073803207048e28091004601ca048d15526723e1a039c019038222848e291dd021e062404893dd06be45247c7830b1e1a041c22c8073047502468af93391d29015600280170382006402a802302ad0156121809122b64f748a84017802e0014010920d1a1a051200bc02300aa005c00c912f226e343408041458ea219540a282950305015600b80551a1a05a40a2405580aa36ac10f405581921e440e091c51a1a00641a8915102de44fa00bd3350caa001400b85c90ea20dbca77832f052a0bb40d8831d05ce2ada00bc01700323e0c1e5912e802f05642b980050382471402a81cb026a08cc00b8e1b0bba020202ad335000a195437280190382471403481350466090402a8f8b1f0a0b147c6405581921e4400c926f052a071c8a88055227d072e0cb837082b3195400281590ea2051414a8183102a0b6409b8129024e088c62382eb156d060e0f681ef03fa08cc0948239156d05a60e080c905b2207409b8cc70251056632a800502b2) (ReplayFast.packedGroup 6 0x7d416980af080a101c9f38161271e1664331822b12e2267c4cb834b132102be1988335062e448c0fa83d480b3035c02c91f10099016606b8007001a02bc035805901de097407d80e100d6001c12e80fb00a902be00380af2a260972057c00d066e15f4199885d015e03fc0be8077019e03ee1c983370afa0cd407d40ff866e15f419a80cd019e0b2c020851701f713f46fc85390d7102be19b857d066621740068007061a033417886b30d7212ec68c8054804f001c057802681af001c06b80ab004f53bc01380e7836a039c07bc1b11a8a0fba073c3370afa0ccc179875f05f203fc35c80d50976346206bc0d7015f012c19b8335035a06bc18180ae81c31e5c84040d7800e0cdc2be8333001a03440088751035a06bc189825d01ca0332068c06b032e001c1998335207a41847e2803704824ab414a80d110120f6c0b940d186660cdc8319243029a00ea012c283050239ca003c0b1000e0cc419a90ae800f0cdc2be8579004a02c40618033009a0cc419990b1215a0f8400390b50352060485d80d1205e216c42f92410f2205d414a93b91a4e3f42068c4cd09aa42f41578e191105001e2be800681970cdc7b18a50804b47c42be8579004a032c18e831519e206c40d982af01ee03440ca912307a617b406386131ce652f407d8281284103462be8025063a42040d840cb8afa00941e681b102fa0a8ca639080804b0bcc012405780ae2f2a061c0191eb902c60f2800a81570014006804c814b076c9c6409985120a34094409784fe4f2a04ac1ff227d024e0f3800a80030c1c00040758e62002a038c1d100d6007c0d9404b80d600ec8f88881003f0be402d401587920802005c0650001001e005821301820202001c00901d20e7c06740018046000400c8005009a001c8978f850066000a003c005009a0a6c003400b8e8e09dc0be881307dd001e7c181ff1f0e0014026800d1f2235cc6bb80068007044c73f400183fe0004001801921ea008c87b800d220a384470790f9000f070c92180372906135466b87190a12116c06183408007000400283be800307fc00c801500460004898800d227a44bc01b84d5000644ec1828ff5000e44dc0d183530f49001e0009131225e000c89d800d227a00dc1828ff50192520c3f792650f220ea4003913502c644cc66a819723e20f1a003c1810fca03747804003800244bc0019137006e0afa001c001226244bc2ff8659001a44f426a8045000a0024001800f00d60c0c4a080070ba2353459c86350c7244cc09f80fd13fe08cc0b082872841001e0029135030228bc00381d903ba27fc1498b38800f065471682cb03f1000e32c8037001a44f41e28f0103d6001c0df80d7226a217c404913302c60ea499240018046003400f80010006452c8a484650016451404b83a703460a84119882719b64fe49df84bd00da12540d98539055221a2005c001000600340058303264245240558ff6801700040019149003e3c0c1d8813d01c20cec8a0914300963fdc09e940906f1000e001800b00e201ac8f8805b016a0be40d981d31ce501c6004806b0afa048c04c81fa8017007c006800100163c3c1da809480170014006800b09aa00dc4ac948307ba0ed40e19243012a07ac7868d591aba0444942400b801609ac09c8f0c800700dc00f800d0002126c00183ed00e2039c055916c80e3003400280cb00e1000e11d800d000600241818b2509aa45c40559002800708ec01b800d000601c48008ec1027a038419d8ffb1ffa02942af4071a542024c26a824b22e1000e00680050d4209aa000c00d00e2000412c88270006451405a832d020d000e6a5865927720b2412c81210211000600f80711fee196403a812700020a540878003038204dc8ee931d27cd01d632c8108800319641d88001052a049a000c3b10002042a038c01f00ea01c412c8827016a4ee414a803702da196411e40718cb202c40fd8233020219640068005019601c2058c00d052a02c4068806b01ce0b048b740d1801a001406580372542135406840cb80161754135925f1e1502c67ff838d200501d600f807527720a5406540758cb201d470281fb0466095c08081fb046609fc006800500e21754135821909aa05f4195806d035a10fa03ac0b100e9043e726824681630a54058410b9c9a098a03ac037052a0adc32c800d000a01c4005826b00ea3c22065c0372812098a049c46729ea4a8404984d51e1d01c604a83951d81007e0069157227e01c48aa801f22a2068c06583df02163fe41c58b72803f01c401b801f001215f40878117024f07ec091c2330201045e004857d00d60a5408b82b7229e0264127821a8133204404c410fa2aa3fe4055c24b0201007e1e08f05027a0cec8a7801f229a0fe413a404b88de4c643fd87f706b6012a038c659015607ec1198071020307048e28e4d026901c61e08f05027a01c2055c295015602c6035803707b60ad2055c659012a3c12038c6591c0a081c0fd4015803207fc0388023000a414c827905d0202005482f8297000a417c32e9053209e4174232849b1f86092c0048a91055e33c40584015800a414401b8465002a3f0c0558037001250c42be81fb0752095402094c7277d02ae14a84d5006e1c64a18887523ae4a2426986f320ad005626a8005015638bc72a813706b600549f38ece80e300640ff8023000a)))) (q (q (ReplayFast.packedGroup 6 0x252012c57906dd004e2b9800129de01cc003c25b2a3500062bc804b00020114003861b0c26075c0d890a705f2546c0038013000201142bc804b0c36184c0eb81b105da039a003c001008a004c02580070ebe1d443ae802700ee0094014817d005e0974016402f816a0092016cc5301fd00a619b857d066602ec063808505060f5a012c04b00261d443af8001008a001c0168315056200941298c5301990096003801300961d443af802d062a0ac40428029005e009c03b8579004a185c3ae857d0d6a14ac06b8635032a0d24069402d805200bc01380770096004c3ae875f000e05f4116808101064ae40604029804e01e40258579004a185c009875f06620cd40148635005a156c1ea8081040a0102016c01300961d7c0138077005205743a88007009200b412e40498026012c3af802700ee00a43ae8579004a185c2d987510afa1ad4384802d81e60342014c04b0af2009430b92b70ce5009e0258579004a185c00983310afa0ccc016840b004e03ec0148383176e19cc25c82810d6900b60258579004a185c009875f06620cd47f5808f005a058401e863b0c6a0f5428d803b040a021a013c04b0af2009430b80130eba0cc4199840b098e0e0c31a863d007a066c01d85a70329009602580130ebe000402280f680030004061806b27f2012c8f881af00d6016c0098007066e15f4199802504ba03943a8802680270004003833706620ccc0098b75093606e42a38a91106e4262009c0130091024e17b8093015202f4903409385fa0bdc0514049809203840038093014e0bf417b951a814f02d419b8333015e00bc1c09207014e208412f40af866e0ccc05785a5240d03ee01585b5005101260708001066e030c199849b0a8e314c57a89cd009e012452b893d05f601dc0d840e1809615e430d861303ae06c4176950c81bb0dac45f404b8002012c00b40d9834e431a04ac24521a901d603a90bf07ce431a03ac3e907c2435200bc1b506660cd40618331215e01a400b8a5080b3265c6b28b08806b004481440018002037402c4013800e01ac19b8333016a39cc5d080af097247cc02d400180b2001c03a80b5066e02ac19983350002004c01a91112242446c5b7912c806b0cdc1998335006a441c88987b51bad00d619b8331066643d4882874521f1004e19b8333066a3dd47b98f771f0204e47bf400180ea02ac19b8331066602540098f8f1f0e3e0c7c884650001004e04a805900ea01341988333006a0cfc009913a812b016403a80b506620ccc19a9149225e0254121846511e1035e19883331d3a536a049c007066e0ccc05a8093015e035c8698c57050249a206bc33706663174a1c93ac815f33f49f593b4812702d4198833329be4b94017407580b2001c198857d066601d4186830f0622096c049823119fa546c23f82fd0d661b340b094de81274d8402c407580b24d8404980750156016406b817d059e02ba06bc09300ea02ac02c80070afa094c05d8085050e029c09286b30ad6319c91786351c5a01041d2886281a3001c2be9361015e05f41298085044e047409283d90183066c02040af816a0cdc198857d0ae615e419a822d05a2020c01d804100f2146c22b83d50aa61b4423f83191c9d024e055805901260cc419985730af20cd405a8081010600ec0208c3100f2146c1ea80d90bea094c33993fb005d024e04980750156016419b83310afa0ccc19a80af02fa058416580cd26d2034c27e855b0dc6536c04d90730d6902be19880590afa0ccc057409380ea0164198857d0666024c0be80af84a602ec04286b508fe4adca6d409380b201d40558007066215f41998573062a0b3c0c981611aa20e84a6f407580b201dc1f781d9272101c627e805480b30164038823500ea02161988333051e0a4436a86d329b501d619b857d06661ad40928e43092e12f425b8608804b0cdc2be833300ea009435a8125092e170c2fb4075851e0a447394071800e0cdc199849b037201c40578071066e001c0dc80751f8e0034049901480eb0cdc199849b00ea3f94121808480eb11940708a91001a3f02038c0d1066e001c0dc8333093601640388075222241ac12080fd001a2a448c680d702ba030473940758662119c5488241220501c619b833122a9016600383370666016424d81b900ea01c406880fb2242090408040fb86620ccc89d84671522090400540d186624002038c007066e016403881b90666126c19880af01a23fd4070c33508ca2a441218fe702723fca068c075000e0cdc02c84dd020102be19b83310666092c548846f08d244c203ac007066e016403881b90666126c02680d1152201d405780e108de11a488440e1866e0ccc19a8f3b1fce03847f4407586660cd406b811501f601d42328177200a00d479f4075866e3d0403a901481f7045419b8333066a11bc234917304de3e5206bc3370662035c8aa83310666119c89d40d7866e0ccc19a900b1e8a408c8098b6f2021034619b8333066a034406b8243033a09040de900b1e8a2a9c81140d7866e0ccc19a80d704964a4c26e8fe701c33f943a28ff281af0cdc1998335224244448968f7f16de446a068c33706620ccc29080af04824002057c337066622147f84071815601c4156801a80e302ac0069081066e01ac02286e50666016424d800f1026017406881d101b601c40ca85ff2246) (q (ReplayFast.packedGroup 6 0xb94032838508ae145472180d3020a015414a80090ae6388c2df801b001a071406491d724ca007e07182848037004c2a38b2515be0e4457a40058052001406780ef0036311c11180811a1a026200dc00501a600a406780ef0002003c0748387054e00640ff804121924974035817d0446373a002c0230052019c00d85510a7a03340028041256204ac5ad875a800b006c29e80cd052a14e427984cd004600a40008005001e05e40c8818d05620c3ca898cdb00264aa40fe822f003e038c0218806803700a4000803f0082063400d855b0a2a020c04392c107560a2403480e90eb5010e90688f700ed006e01f8041005201ec0368067004607fc27e820105ca088c189801b188d00fe014807b00da019c01181ff0a2e4ac401c84fd007e2d6c021407b80ce008c000803b007a064428b807b07a9019e014800103fe15742b182ef00de00f41b183ab00ce115c04092af26b1019e01d80290446311c077810d00bd00a60ff800f00ce00a401d803d031a015403f85170aaa0ee427e407f805200f400780670076063402a85170322006401183d48053008c03f8067001e00a428b840900320f546a18001253101fe03381ff001e0104023818d00aa000403e855d0aaa053a03bc1ed00ed019e000801900ce01fc2ad856308420214a6c84fb07aa06446a18279007501fe033807f010b0244170803b1c024a6490a407f803207fc1d594d90a2a115c117935901020a349544067803207fc2a8855309e6033c07683ab266a115c96c806680f701ec2288201010602e415e407b879200f42068d5480ef428c45590aa80e707fc06980cd0a2a0e5a035c55b0a360eaa034c047000207fc06686db01d610840be855d0ac602dc11382108043032401087ef2482047c92383c080b70f3c05040538dd6034a015c02b018500ce2e080c90fde00c63ec8118805f475c071402b864605d41c488090c3247f403a839c801f008c00780b10025003e1da802b001e02043a3827703ee0a0c0be402b83fe0ed41c7800f010e011c28d831d06222eb40588019253600bc06784fd1bf215541ea88130076432442c8016801f084c10c83b504ee05f4023831103fe00ac1c7800f0ab6158c2a980b9006203e4864818b00320f52018c5530ab64c8c1b9400f805601fc01880cf001e000407483aa801f02c41098221005601fc1c780311b66033c06981f10032037c10c8295062207f4007804d20e6012400080ed041a4a6c1e985790ae60984029855d0066016c31e94ad0c2d016e044853505721b7a019c0c30066177435a87e1076e0fc4873405384c215cc2bc83d306220804046840700761bec025c617002d00c600c838f005607fc018853b0aaa145c2668311075202c410983d5102600ec864806500c62164061803300ea0e6c42b87a700d2014a018c517040213f41e983c900964cc2015c2190426020c015865f087609dc0be804700620f4c0b284ed019d00c610c82130056197c13b817d008e0ea40418441088a50fc0588221003e07f41c7800f07aa01ec202803b02f20764018820d204e42d485e87170bc100ae041805b000200aa02dc2190426003c28d83b50082011c13b8813032900ae041821904260e3c0158019076a0d34110821904260ed422b82770ac605f4027c3d5008d00ae0418221005602c4007804d01860e3c01980830432084c0fe85630896130425f8421076a0f5413b881302fa00ec0ef81e30b823b8c13990b2809701fc0f880d3019a145c04d83d50ac6012600083aa808f00f40ed8040805f07dc0408283010e130c04d8001253900a60148054805b021c016801f08aa42b2016c08105964b7c84d8193218a021c26183170cc6176486681ff03ea00ae00c845680530c541868c4704524aca013cc451c42021a012d51304e1007e00c90b880270064857400f843a3434094808102560a3462382a92a2607ca000c0010011001e06983eb019900062b9800116aa000400283370666001c007801f0936151c00980c3004a314c17c83330af20cd457a861b00e900960008005066e004c0618333000e007c2a3849b139a2bd40278a570052033200fc00f004a01ac05f802500d6007c0074025800e009401480e6804b003c10a8001000a003c01283350186001c5bb8333005a01d40658e6f01b100962bc802501860ccc19a807514a1003e2b9802f0001001e2b98001005e001c0008005001e0b54013802b05f20bd417e8cfd0186022c19b83330af20cd404e91f30c36128425d807516062c3c545896b0d320932015c007066e0ccc049802b00020014013951b061a15e4728861b002d00ae0008005004e030c01580a905e60bdc1998579066a186c023402b800e012405e84b9005501260008005066e030c1998579066a125429c80d5005204bc023c07514a224e402389c6804f01ac07a805a800f001c009c06b0ae600048f8805b05f200ba003c001000a0ccc19a80c30026001c0da80750196294404a80d916de069c8774007800e00042b98027005f311c98a8072804f15e4012c75f0c35001e000857329de01cc17c8006802715f42bc80270ea2009401480130e2500960128026805b15e430d4027804e0002014c573000253bc04f40138ae600040098027004a53bc17c8072804f001400b4013899a0cd40008005018600cc1998013004a01d452880cb01ba) (ReplayFast.packedGroup 5 0x5400180178002108200ac00303fe00140078011000e0b2c15880ab052a05e42ae85550ac6536426687070e0213ec0098bc7075200f4023840f081a01e40ca85f31df60eac2c6845680230014001804d02f207fc00080650022037c0768015062e0c541658e21004e057c06982e51c76133410080190012008c2b984fd0156004c0619413005a00dc1f0839d10ae21543d3921d00a2046c031803d080e228c2de87d8802b00040028003009a05e40ff801b03fa21fc00a831d016e0a2c11381950106006471d84570ac612fc21085ed006500560028001003607f400880ed000635140bc800f046205f4a12804703ba005c0cf8014802f03b46c280650002003c01482010a2e01540558021002e0022014c3a9000a01342ae801f0156008400980c3282600dc03a8b690731007e0ff800f00e1006e00880ed000207fc0018d45001e021c0408e3b016e05f4004802303ba15e430b8017015601c2008c0650002000c6a28179001e0334067829505960ac426684fb0e0a02ac00980370055000e00182cf002203a404b817d01b60292008c0190022033c000800f019a0e1c27384fb052a07fc00181fd02f2007c00d800d2826047c009802f0fd1007e000856300de0eac22b822701b6017a00dc011019e000400780cd070e139c19484fb099a07fc0028003059e080401f849f07b210ac018401183fe001400780250002000c43f82cf00ca05e407880110ab615740358e430092011c21584510a2a06540be8385020a0154004828b0ae6388c2df801b001a007a008c0f103fe000c008804904020bbc0378457044e036c02e40218b92185a008c029004607fc002800f004a0004001887f059e07f403281790ac6169401f8813093e0a2c1ec842b089612fc00880090ae6388c2df8035003d007600e8794803f07fc002800f0062071406484cd23ae4994069801b052a007a008c5c500460004032817903fe001400785ef0bda17040088021099a034c14a80430c2a1c0c0db8035019220740f6903a808707fc0028001004213340698295032e332c0e24035801a504c0098b75215a0e548584021804200c666b817e802300140ff800f019200443f782950062034c6c383a2802303243f79265103a00c401a801103da08da01fc0051c5a0064027402981e207fc0078003059e053c02a400380020014007808701020b9400180292552525c18e8315032a16340e682b1019a01cc07883748053021c001845305ca020400786db016e0b2c15883130652011c1b182008007000c0008179000a07fc007805b032600a4035827c8053006401e806f01020004a4b8087255e07fc002800f004a))) (q (ReplayFast.packedGroup 4 0x5400682b2802b151c5568a2902d6295a008c01900060104002800709f6380428b84f304020b9400783d5093e2e94008400780ca033c0058019000d002e0018e01008200ec043808105ca146c000820101e203b403e831d2539001e00380030076002c00a832703aa078c00485790095005606982ad054e000c700804100760014007851b002a05f411881e301664cd41ea401580060c74008c0011c61002e00380d3055a0a9c06780031c0201040ff800106524324074806b001208040be83271bfa15f425085a5097e09a406282872656151c5928a29133e27e44b78ac50a0e0b0c00e400781a60a5406780031c0201040558001065203a4035820100160b92001c00f00060c3400380d3055a0152003c00502f2008c26680070a7a033414a80110752000c176803900be0c34188819507a201340008bc707620ba47c240118006001c29e80cd05da15540308016800f000c003855b0aba145428b8087021a00041d593bf0841002e00581fd0449001e011800500060c341888195003e0ab42e280cd05fa0064003864f1859001e187830d000a07fc00782311b9d000e00780030022001c16582b1266a00640088003001e07fc0bc8007052a0b2c15880ab00360ea40098bc7099a53642a98551019e150c00a83d503164d0422b83268037) (q (ReplayFast.packedGroup 3 0x1406683af00fa040c022851b040213c40ff82b1070e0c54166808b0032336c00493bf07aa115c12f81b30ba2198c34a85ff00b200440568752802326446b28ad4800f003400280031c02010401d800f000e145c100853d019a0e94188810d0002018403e400d83fe001400180410aa60b940bd8007800a003c02940058006380402080070a2e13cc10085a500220df400281ff0006010400384fb099a0ea400a842b006200346218012802b07fc002800f004a000c7008041000e145c279820109f600641ea849f00224324000806505ca169426683a90076020c1ec84c709924a0c16480cd00ae00242b985bf1c46) (ReplayFast.packedGroup 1 0x780030076380400280070016000406683af00fa002417680608013001c04380030082000401d800d0016033c3878e01001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42104 : (runProg 6 (evenMask 217) (s42104,get4 s42104 0) p42104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h83 h85 h103 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u78 := (R u77 (R u74 (R u70 Z702 70) 74) 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s42104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z7360 u34 34),(R u1 Z4 1)⟩,⟨Z1311,Z4298,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z5437,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2795,(R Z6432 u83 83),Z2795,Z2795⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),Z3710,Z7549,(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78)⟩,⟨(R u96 Z1444 96),Z4466,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z5588,Z2226,Z2226⟩,⟨Z2988,Z6664,Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3876,(R Z7694 u34 34),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1631 32),(R Z4639 u103 103),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),Z5782,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3141,(R Z6839 u34 34),Z3141,Z3141⟩⟩,⟨⟨(R u21 Z1102 21),(R Z4126 u78 78),Z7776,(R u21 Z1102 21)⟩,⟨Z1864,Z4990,Z1864,Z1864⟩,⟨(R u113 Z2520 113),Z6153,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3320,Z7127,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z184,Z3564,Z7395,Z184⟩,⟨(R u74 Z1343 74),Z4334,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2115,Z5467,Z2115,Z2115⟩,⟨Z2843,Z6524,Z2843,Z2843⟩⟩,⟨⟨Z557,Z3764,(R Z7582 u83 83),Z557⟩,⟨(R Z1489 u13 13),Z4512,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨(R (R Z3021 u51 51) u57 57),Z6732,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z920,(R Z3978 u78 78),Z7716,Z920⟩,⟨(R u96 Z1654 96),Z4671,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2399 u78 78),(R Z5832 u103 103),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3175,Z6864,Z3175,Z3175⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4170 u78 78),Z7801,(R u21 Z1160 21)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5183 u78 78),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2648,Z6285,Z2648,Z2648⟩,⟨Z3353,Z7146,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z3644,Z7515,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨Z1374,Z4367,Z1374,Z1374⟩,⟨(R u74 Z2169 74),Z5502,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2878,(R Z6556 u34 34),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z605 74),Z3823,(R Z7598 u83 83),(R u74 Z605 74)⟩,⟨(R u32 Z1532 32),Z4563,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z5697,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3061,(R Z6769 u34 34),Z3061,Z3061⟩⟩,⟨⟨Z995,Z4032,(R Z7742 u34 34),Z995⟩,⟨(R Z1760 u66 66),Z4703,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2434 112),Z5869,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3222,Z7061,Z3222,Z3222⟩⟩,⟨⟨(R u32 Z1209 32),Z4214,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1958,Z5357,Z1958,Z1958⟩,⟨(R Z2679 u115 115),Z6368,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3430,Z7309,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z3671,Z7531,(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨Z1409,Z4414,Z1409,Z1409⟩,⟨Z2199,(R Z5543 u103 103),Z2199,Z2199⟩,⟨Z2942,Z6603,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u13 13),Z3856,(R Z7619 u83 83),(R Z746 u13 13)⟩,⟨(R u32 Z1578 32),Z4606,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z5741,Z2327,Z2327⟩,⟨Z3103,(R Z6807 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R Z1037 u83 83),Z4074,(R Z7758 u34 34),(R Z1037 u83 83)⟩,⟨(R Z1839 u34 34),Z4730,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2480 112),Z6000,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3258,(R Z7099 u83 83),Z3258,Z3258⟩⟩,⟨⟨(R u96 Z1245 96),Z4258,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1990,Z5397,Z1990,Z1990⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6408 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3465,(R Z7330 u83 83),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3524,Z7366,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R Z1328 u10 10),Z4306,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2071 112),Z5444,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6437 u83 83),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),Z3721,Z7553,(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨(R u96 Z1451 96),(R Z4482 u103 103),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z5606,Z2230,Z2230⟩,⟨Z2993,Z6676,Z2993,Z2993⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3881,Z7698,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),(R Z4644 u103 103),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),Z5786,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3152,(R Z6843 u34 34),Z3152,Z3152⟩⟩,⟨⟨Z1134,(R Z4138 u78 78),Z7780,Z1134⟩,⟨Z1868,Z5001,Z1868,Z1868⟩,⟨(R u113 Z2551 113),Z6164,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3324,(R Z7131 u34 34),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3591,(R Z7492 u83 83),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z4348,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2135 u73 73),Z5475,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2853,(R Z6533 u34 34),Z2853,Z2853⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3771,(R Z7586 u83 83),(R (R Z564 u67 67) u73 73)⟩,⟨(R u77 Z1504 77),(R Z4522 u103 103),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2249 48),Z5660,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3031,(R Z6738 u34 34),Z3031,Z3031⟩⟩,⟨⟨(R Z933 u66 66),Z3990,Z7728,(R Z933 u66 66)⟩,⟨Z1659,Z4679,Z1659,Z1659⟩,⟨(R u48 Z2404 48),Z5852,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3184,Z6870,Z3184,Z3184⟩⟩,⟨⟨Z1167,(R Z4182 u78 78),Z7805,Z1167⟩,⟨Z1924,Z5281,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6351 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3385,Z7153,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z309,Z3651,Z7519,Z309⟩,⟨Z1378,Z4379,Z1378,Z1378⟩,⟨Z2176,Z5507,Z2176,Z2176⟩,⟨Z2891,(R Z6568 u34 34),Z2891,Z2891⟩⟩,⟨⟨Z616,Z3827,(R Z7602 u83 83),Z616⟩,⟨(R u96 Z1546 96),Z4574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z5711,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,Z6777,Z3077,Z3077⟩⟩,⟨⟨Z1002,Z4042,(R Z7746 u34 34),Z1002⟩,⟨Z1765,Z4711,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R Z5914 u34 34),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3233,Z7084,Z3233,Z3233⟩⟩,⟨⟨(R u32 Z1216 32),Z4226,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u70 Z1963 70),Z5372,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u113 Z2718 113),Z6377,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3437,Z7314,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z3680,Z7536,(R Z379 u6 6)⟩,⟨Z1413,Z4422,Z1413,Z1413⟩,⟨Z2205,(R Z5563 u103 103),Z2205,Z2205⟩,⟨Z2962,Z6616,Z2962,Z2962⟩⟩,⟨⟨(R u77 Z761 77),Z3861,(R Z7624 u83 83),(R u77 Z761 77)⟩,⟨(R u32 Z1582 32),Z4614,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z5746,Z2332,Z2332⟩,⟨Z3109,(R Z6812 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z1041,(R Z4090 u103 103),(R Z7762 u34 34),Z1041⟩,⟨Z1846,Z4865,Z1846,Z1846⟩,⟨(R u112 Z2485 112),Z6028,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3264,(R Z7103 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4270,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1996,Z5407,Z1996,Z1996⟩,⟨Z2774,(R (R Z6412 u34 34) u83 83),Z2774,Z2774⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3540,Z7375,Z154⟩,⟨Z1335,Z4311,Z1335,Z1335⟩,⟨(R Z2079 u103 103),Z5453,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2822,(R Z6495 u34 34),Z2822,Z2822⟩⟩,⟨⟨Z522,Z3741,Z7558,Z522⟩,⟨(R u96 Z1458 96),Z4492,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z5616,Z2234,Z2234⟩,⟨Z2997,Z6692,Z2997,Z2997⟩⟩,⟨⟨Z894,Z3885,Z7703,Z894⟩,⟨(R u96 Z1645 96),Z4650,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z5803,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3156,Z6848,Z3156,Z3156⟩⟩,⟨⟨(R u70 Z1140 70),(R Z4152 u78 78),Z7791,(R u70 Z1140 70)⟩,⟨Z1873,Z5015,Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R Z6244 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,(R Z7136 u34 34),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3614,(R Z7496 u83 83),(R Z192 u67 67)⟩,⟨Z1355,Z4354,Z1355,Z1355⟩,⟨(R (R Z2158 u10 10) u34 34),Z5479,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2865,(R Z6540 u34 34),Z2865,Z2865⟩⟩,⟨⟨Z590,Z3794,(R (R Z7590 u34 34) u83 83),Z590⟩,⟨(R Z1514 u85 85),Z4538,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2259 48),Z5667,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3046 u115 115),Z6742,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4006,(R Z7734 u34 34),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4690,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2408 48),Z5857,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3193,Z6879,Z3193,Z3193⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z4188 u78 78),Z7813,(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1948 u6 6),Z5337,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2671,Z6359,Z2671,Z2671⟩,⟨Z3393,Z7159,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3656,(R Z7523 u34 34),(R Z322 u3 3)⟩,⟨Z1390,(R Z4392 u103 103),Z1390,Z1390⟩,⟨(R u74 Z2180 74),(R Z5524 u103 103),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u113 Z2927 113),Z6580,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u77 (R Z667 u73 73) 77) u78 78),Z3831,(R Z7606 u83 83),(R (R u77 (R Z667 u73 73) 77) u78 78)⟩,⟨(R u96 Z1558 96),Z4582,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,Z5722,Z2306,Z2306⟩,⟨Z3086,Z6797,Z3086,Z3086⟩⟩,⟨⟨Z1027,(R Z4050 u78 78),(R Z7750 u34 34),Z1027⟩,⟨(R (R Z1789 u3 3) u51 51),Z4718,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),Z5976,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3248,Z7088,Z3248,Z3248⟩⟩,⟨⟨(R u96 Z1229 96),Z4238,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u70 Z1969 70),Z5377,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2734,Z6385,Z2734,Z2734⟩,⟨Z3454,(R (R Z7322 u34 34) u83 83),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z385,Z3688,Z7540,Z385⟩,⟨(R u32 Z1420 32),(R Z4438 u103 103),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,Z5574,Z2212,Z2212⟩,⟨(R (R Z2971 u50 50) u57 57),Z6629,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z765 77),Z3866,(R Z7630 u83 83),(R u77 Z765 77)⟩,⟨(R u96 Z1602 96),Z4620,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2336 77),Z5751,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6829 u34 34),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4102,(R Z7768 u34 34),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1851,Z4951,Z1851,Z1851⟩,⟨(R u113 Z2508 113),(R Z6120 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7118 u34 34),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1281,Z4279,Z1281,Z1281⟩,⟨Z2030,Z5413,Z2030,Z2030⟩,⟨Z2780,(R Z6416 u83 83),Z2780,Z2780⟩,⟨Z3498,Z7351,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3559,Z7386,Z159⟩,⟨(R u74 Z1339 74),Z4318,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5462,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2838 u103 103) u115 115),Z6508,(R (R Z2838 u103 103) u115 115),(R (R Z2838 u103 103) u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3760,(R (R Z7578 u34 34) u83 83),(R (R Z538 u3 3) u9 9)⟩,⟨Z1473,Z4502,Z1473,Z1473⟩,⟨Z2238,Z5638,Z2238,Z2238⟩,⟨Z3006,Z6701,Z3006,Z3006⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z3951,Z7708,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z4666,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z5825 u103 103),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3164,Z6857,Z3164,Z3164⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4162 u78 78),Z7797,(R u21 Z1149 21)⟩,⟨(R Z1894 u53 53),(R Z5154 u78 78),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2628,Z6264,Z2628,Z2628⟩,⟨Z3335,Z7140,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3618,(R Z7500 u83 83),(R u70 Z289 70)⟩,⟨Z1368,Z4362,Z1368,Z1368⟩,⟨Z2165,Z5494,Z2165,Z2165⟩,⟨Z2870,(R Z6544 u34 34),Z2870,Z2870⟩⟩,⟨⟨(R u74 Z595 74),Z3810,(R (R Z7594 u34 34) u83 83),(R u74 Z595 74)⟩,⟨(R u32 Z1522 32),Z4547,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),(R Z5683 u103 103),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3051 u115 115),Z6747,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z990,(R Z4020 u103 103),(R Z7738 u34 34),Z990⟩,⟨Z1749,Z4696,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z5863,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3207,(R Z7055 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4202,Z7838,(R (R Z1200 u83 83) u85 85)⟩,⟨(R u70 Z1954 70),Z5347,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R Z2675 u115 115),(R Z6364 u34 34),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3399,Z7168,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3665,(R Z7527 u34 34),(R (R Z347 u67 67) u69 69)⟩,⟨Z1402,Z4402,Z1402,Z1402⟩,⟨Z2189,(R Z5534 u103 103),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6596,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3850,(R Z7613 u83 83),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1574 32),Z4587,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2317 u13 13),(R Z5730 u103 103),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3094,Z6801,Z3094,Z3094⟩⟩,⟨⟨Z1031,Z4062,(R Z7754 u34 34),Z1031⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z4723,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2476 112),(R Z5989 u34 34),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3252,Z7093,Z3252,Z3252⟩⟩,⟨⟨(R u96 Z1238 96),Z4247,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1980,Z5384,Z1980,Z1980⟩,⟨Z2754,Z6396,Z2754,Z2754⟩,⟨Z3460,(R Z7326 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z392 70),Z3704,Z7545,(R u70 Z392 70)⟩,⟨(R u32 Z1430 32),Z4454,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z5581,Z2219,Z2219⟩,⟨Z2983,Z6648,Z2983,Z2983⟩⟩,⟨⟨Z775,Z3872,(R Z7690 u34 34),Z775⟩,⟨(R u96 Z1606 96),(R Z4631 u103 103),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2340 77),(R Z5764 u103 103),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3134,Z6833,Z3134,Z3134⟩⟩,⟨⟨Z1095,Z4116,Z7772,Z1095⟩,⟨Z1858,Z4979,Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z6132 u34 34),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7122,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1305 u73 73),Z4292,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2039 48),Z5427,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2784,(R Z6426 u83 83),Z2784,Z2784⟩,⟨Z3505,(R Z7355 u34 34),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R Z7361 u34 34),(R u1 Z7 1)⟩,⟨Z1312,Z4299,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z5439,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2796,(R Z6433 u83 83),Z2796,Z2796⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),Z3712,Z7550,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78)⟩,⟨(R u96 Z1445 96),Z4470,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z5597,Z2227,Z2227⟩,⟨Z2990,Z6665,Z2990,Z2990⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3878,(R Z7695 u34 34),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),(R Z4640 u103 103),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),Z5783,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3144,(R Z6840 u34 34),Z3144,Z3144⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4130 u78 78),Z7777,(R u21 Z1104 21)⟩,⟨Z1865,Z4995,Z1865,Z1865⟩,⟨(R (R u113 Z2521 113) u115 115),Z6155,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3321,(R Z7128 u34 34),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z185,Z3566,Z7397,Z185⟩,⟨(R u74 Z1347 74),(R Z4338 u103 103),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2130,Z5468,Z2130,Z2130⟩,⟨Z2846,Z6525,Z2846,Z2846⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3765,(R Z7583 u83 83),(R (R Z559 u67 67) u73 73)⟩,⟨(R u77 Z1498 77),Z4514,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2243 48),Z5656,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3022 u57 57),Z6734,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z930 u66 66),(R Z3980 u78 78),Z7718,(R Z930 u66 66)⟩,⟨(R u96 Z1655 96),Z4674,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R Z5833 u103 103),Z2401,Z2401⟩,⟨Z3179,Z6865,Z3179,Z3179⟩⟩,⟨⟨(R u21 Z1161 21),(R Z4172 u78 78),Z7802,(R u21 Z1161 21)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5188 u78 78),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6288,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3355,Z7147,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z299 u66 66) 70) u78 78),Z3645,Z7516,(R (R u70 (R Z299 u66 66) 70) u78 78)⟩,⟨Z1375,Z4370,Z1375,Z1375⟩,⟨Z2170,Z5503,Z2170,Z2170⟩,⟨Z2879,(R Z6560 u34 34),Z2879,Z2879⟩⟩,⟨⟨(R u74 Z606 74),Z3824,(R Z7599 u83 83),(R u74 Z606 74)⟩,⟨(R u32 Z1533 32),Z4566,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z5700,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3066,Z6770,Z3066,Z3066⟩⟩,⟨⟨Z997,Z4034,(R Z7743 u34 34),Z997⟩,⟨(R Z1761 u66 66),Z4706,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2437 112),Z5870,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3225,Z7064,Z3225,Z3225⟩⟩,⟨⟨(R u32 Z1210 32),Z4218,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u70 Z1959 70),Z5363,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2708 113),Z6372,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3432,(R Z7310 u34 34),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z353,Z3674,Z7532,Z353⟩,⟨(R Z1410 u83 83),Z4415,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2201,Z5547,Z2201,Z2201⟩,⟨Z2946,Z6604,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u13 13),Z3857,(R Z7620 u83 83),(R Z747 u13 13)⟩,⟨(R u32 Z1579 32),Z4607,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u77 Z2328 77),Z5742,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3104,(R (R Z6808 u34 34) u83 83),Z3104,Z3104⟩⟩,⟨⟨(R Z1038 u83 83),Z4078,(R Z7759 u34 34),(R Z1038 u83 83)⟩,⟨(R Z1840 u34 34),Z4731,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2481 112),Z6005,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3260,(R Z7100 u83 83),Z3260,Z3260⟩⟩,⟨⟨(R u96 Z1247 96),Z4260,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1991,Z5398,Z1991,Z1991⟩,⟨Z2762,(R (R Z6409 u34 34) u83 83),Z2762,Z2762⟩,⟨Z3467,(R Z7343 u34 34),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3525,Z7368,(R u1 Z38 1)⟩,⟨Z1329,Z4307,Z1329,Z1329⟩,⟨(R u112 Z2073 112),Z5445,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6444 u83 83),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z512,Z3733,Z7554,Z512⟩,⟨(R u96 Z1452 96),(R Z4484 u103 103),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z5607,Z2231,Z2231⟩,⟨Z2994,Z6680,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3882,Z7699,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1642 32),(R Z4646 u103 103),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z5787,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3153,(R Z6844 u34 34),Z3153,Z3153⟩⟩,⟨⟨(R u70 Z1137 70),(R Z4142 u78 78),Z7783,(R u70 Z1137 70)⟩,⟨Z1869,Z5006,Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z6168,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,(R Z7132 u34 34),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3593,(R Z7493 u83 83),(R (R Z189 u66 66) u67 67)⟩,⟨Z1351,Z4350,Z1351,Z1351⟩,⟨Z2136,Z5476,Z2136,Z2136⟩,⟨Z2856,(R Z6534 u34 34),Z2856,Z2856⟩⟩,⟨⟨Z565,Z3773,(R Z7587 u83 83),Z565⟩,⟨Z1505,Z4530,Z1505,Z1505⟩,⟨(R u48 Z2253 48),Z5661,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3032,Z6739,Z3032,Z3032⟩⟩,⟨⟨(R Z934 u66 66),Z3994,Z7730,(R Z934 u66 66)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4682,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2405 48),Z5853,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3189,Z6871,Z3189,Z3189⟩⟩,⟨⟨Z1173,(R Z4184 u78 78),Z7806,Z1173⟩,⟨Z1927,Z5321,Z1927,Z1927⟩,⟨Z2665,(R Z6352 u83 83),Z2665,Z2665⟩,⟨Z3388,Z7154,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z310,Z3652,Z7520,Z310⟩,⟨Z1380,Z4382,Z1380,Z1380⟩,⟨(R u74 Z2177 74),Z5508,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2892,Z6572,Z2892,Z2892⟩⟩,⟨⟨(R u77 Z660 77),Z3828,(R Z7603 u83 83),(R u77 Z660 77)⟩,⟨(R u96 Z1547 96),Z4575,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2292,Z5712,Z2292,Z2292⟩,⟨Z3078,(R Z6793 u83 83),Z3078,Z3078⟩⟩,⟨⟨Z1005,Z4043,(R Z7747 u34 34),Z1005⟩,⟨Z1770,Z4714,Z1770,Z1770⟩,⟨(R u48 Z2464 48),Z5922,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3234,(R Z7085 u34 34),Z3234,Z3234⟩⟩,⟨⟨(R u32 Z1218 32),Z4230,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u70 Z1966 70),Z5373,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3439,Z7315,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 Z380 70),Z3682,Z7537,(R u70 Z380 70)⟩,⟨(R u32 Z1414 32),Z4426,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2206,(R Z5564 u103 103),Z2206,Z2206⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u77 Z762 77),Z3862,(R Z7627 u83 83),(R u77 Z762 77)⟩,⟨(R u96 Z1599 96),Z4615,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z5747,Z2333,Z2333⟩,⟨Z3115,(R Z6813 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4092 u103 103),(R Z7763 u34 34),(R u21 Z1044 21)⟩,⟨Z1847,Z4899,Z1847,Z1847⟩,⟨(R u112 Z2487 112),Z6115,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7104 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4274,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1998,Z5410,Z1998,Z1998⟩,⟨Z2775,(R Z6413 u83 83),Z2775,Z2775⟩,⟨Z3493,Z7347,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3553,Z7381,Z156⟩,⟨(R u74 Z1336 74),Z4314,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2083,Z5454,Z2083,Z2083⟩,⟨(R (R Z2834 u103 103) u115 115),(R Z6496 u34 34),(R (R Z2834 u103 103) u115 115),(R (R Z2834 u103 103) u115 115)⟩⟩,⟨⟨Z531,Z3756,Z7562,Z531⟩,⟨Z1463,Z4494,Z1463,Z1463⟩,⟨Z2235,Z5619,Z2235,Z2235⟩,⟨Z2998,Z6693,Z2998,Z2998⟩⟩,⟨⟨Z895,Z3886,Z7705,Z895⟩,⟨(R u96 Z1647 96),Z4659,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z5807,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3157,Z6850,Z3157,Z3157⟩⟩,⟨⟨(R u70 Z1141 70),(R Z4154 u78 78),Z7792,(R u70 Z1141 70)⟩,⟨Z1875,Z5016,Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z6252,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3329,Z7137,Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3615,(R Z7497 u83 83),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1360,Z4355,Z1360,Z1360⟩,⟨(R Z2159 u10 10),Z5488,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2866,(R Z6541 u34 34),Z2866,Z2866⟩⟩,⟨⟨(R Z591 u10 10),Z3795,(R (R Z7591 u34 34) u83 83),(R Z591 u10 10)⟩,⟨Z1519,Z4539,Z1519,Z1519⟩,⟨(R u48 Z2260 48),Z5671,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3047 u115 115),Z6743,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4010,(R Z7735 u34 34),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),Z5858,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3201,Z6880,Z3201,Z3201⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4190,Z7817,(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z1950 u6 6) u34 34),Z5339,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2672,(R Z6361 u34 34),Z2672,Z2672⟩,⟨Z3394,Z7161,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3660,(R Z7524 u34 34),(R Z323 u3 3)⟩,⟨Z1396,Z4394,Z1396,Z1396⟩,⟨(R u74 Z2181 74),Z5526,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u113 Z2928 113),Z6584,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),Z3832,(R Z7607 u83 83),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78)⟩,⟨(R u96 Z1560 96),Z4583,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2307,Z5723,Z2307,Z2307⟩,⟨Z3087,Z6798,Z3087,Z3087⟩⟩,⟨⟨Z1028,(R Z4052 u78 78),(R Z7751 u34 34),Z1028⟩,⟨(R (R Z1791 u3 3) u51 51),Z4719,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),(R Z5977 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3249,Z7089,Z3249,Z3249⟩⟩,⟨⟨(R u96 Z1232 96),Z4242,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u70 Z1970 70),Z5381,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2748,Z6386,Z2748,Z2748⟩,⟨Z3455,(R Z7323 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z386,Z3699,Z7541,Z386⟩,⟨(R u32 Z1424 32),Z4442,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2214,Z5576,Z2214,Z2214⟩,⟨Z2973,Z6632,Z2973,Z2973⟩⟩,⟨⟨(R u77 Z766 77),Z3868,(R Z7632 u83 83),(R u77 Z766 77)⟩,⟨(R u96 Z1603 96),(R Z4626 u103 103),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2337 77),Z5757,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6830,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4106,Z7769,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1854,Z4954,Z1854,Z1854⟩,⟨(R u113 Z2509 113),(R Z6129 u34 34),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7119,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1301 u73 73),(R Z4282 u103 103),(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2032 48),Z5414,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2781,(R Z6420 u83 83),Z2781,Z2781⟩,⟨Z3500,Z7352,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3560,Z7392,Z160⟩,⟨Z1340,Z4322,Z1340,Z1340⟩,⟨(R (R Z2108 u9 9) u57 57),Z5463,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2839 u103 103) u115 115),Z6512,(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩⟩,⟨⟨Z544,Z3761,(R Z7579 u83 83),Z544⟩,⟨(R u21 Z1477 21),Z4506,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2239,Z5642,Z2239,Z2239⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z3967,Z7710,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z4667,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),(R Z5827 u103 103),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3165,Z6858,Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1151 21),(R Z4164 u78 78),Z7798,(R u21 Z1151 21)⟩,⟨(R Z1896 u53 53),(R Z5161 u78 78),(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2645,Z6269,Z2645,Z2645⟩,⟨Z3337,Z7141,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z3619,(R Z7512 u34 34),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨Z1369,Z4363,Z1369,Z1369⟩,⟨(R u74 Z2166 74),Z5496,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2872,(R Z6548 u34 34),Z2872,Z2872⟩⟩,⟨⟨Z599,Z3813,(R (R Z7595 u34 34) u83 83),Z599⟩,⟨(R u32 Z1523 32),Z4550,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),(R Z5684 u103 103),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3052,Z6765,Z3052,Z3052⟩⟩,⟨⟨Z991,Z4026,(R Z7739 u34 34),Z991⟩,⟨Z1750,Z4698,Z1750,Z1750⟩,⟨(R u112 Z2430 112),Z5864,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3208,Z7057,Z3208,Z3208⟩⟩,⟨⟨Z1201,Z4206,Z7849,Z1201⟩,⟨Z1955,Z5351,Z1955,Z1955⟩,⟨(R Z2676 u115 115),Z6365,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3424,Z7169,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z3666,(R Z7528 u34 34),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨Z1405,Z4406,Z1405,Z1405⟩,⟨Z2191,Z5538,Z2191,Z2191⟩,⟨(R u113 Z2936 113),Z6597,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z3852,(R Z7614 u83 83),(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1575 32),(R Z4590 u103 103),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u13 13),(R Z5731 u103 103),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3099,Z6802,Z3099,Z3099⟩⟩,⟨⟨Z1034,Z4064,(R Z7755 u34 34),Z1034⟩,⟨Z1818,Z4724,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R Z5990 u34 34),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3253,(R Z7096 u83 83),Z3253,Z3253⟩⟩,⟨⟨(R u96 Z1241 96),Z4250,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1981,Z5385,Z1981,Z1981⟩,⟨(R (R Z2755 u50 50) u53 53),Z6398,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3462,(R Z7327 u83 83),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 Z395 70),Z3706,Z7546,(R u70 Z395 70)⟩,⟨(R u32 Z1431 32),Z4458,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z5582,Z2223,Z2223⟩,⟨Z2984,Z6652,Z2984,Z2984⟩⟩,⟨⟨Z777,Z3873,(R Z7691 u34 34),Z777⟩,⟨(R u96 Z1607 96),(R Z4634 u103 103),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2341 77),(R Z5767 u103 103),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3135,Z6834,Z3135,Z3135⟩⟩,⟨⟨(R u21 Z1096 21),Z4118,Z7773,(R u21 Z1096 21)⟩,⟨Z1859,Z4980,Z1859,Z1859⟩,⟨(R u113 Z2517 113),Z6136,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7123,Z3317,Z3317⟩⟩,⟨⟨(R Z1306 u73 73),Z4294,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u48 Z2041 48),Z5429,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2785,(R Z6427 u83 83),Z2785,Z2785⟩,⟨Z3506,(R Z7356 u34 34),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7362,(R u1 Z14 1)⟩,⟨Z1314,Z4302,Z1314,Z1314⟩,⟨(R u112 Z2067 112),Z5441,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2797,(R Z6435 u83 83),Z2797,Z2797⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3716,Z7551,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z4474,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z5598,Z2228,Z2228⟩,⟨Z2991,Z6668,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3879,(R Z7696 u34 34),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1634 32),(R Z4642 u103 103),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2351 48),Z5784,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3147,(R Z6841 u34 34),Z3147,Z3147⟩⟩,⟨⟨(R Z1121 u6 6),(R Z4132 u78 78),Z7778,(R Z1121 u6 6)⟩,⟨Z1866,Z4996,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6156,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3322,(R Z7129 u34 34),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z186,Z3572,(R Z7490 u83 83),Z186⟩,⟨Z1348,(R Z4339 u103 103),Z1348,Z1348⟩,⟨(R Z2133 u73 73),Z5470,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2847,Z6528,Z2847,Z2847⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3767,(R Z7584 u83 83),(R (R Z560 u67 67) u73 73)⟩,⟨Z1499,Z4518,Z1499,Z1499⟩,⟨(R u48 Z2247 48),Z5657,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6735 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z931,Z3982,Z7719,Z931⟩,⟨(R u96 Z1656 96),Z4676,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z5836 u103 103),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3181,Z6866,Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1163 21),(R Z4174 u78 78),Z7803,(R u21 Z1163 21)⟩,⟨(R Z1922 u69 69),(R Z5191 u78 78),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6349 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z300,Z3647,Z7517,Z300⟩,⟨Z1376,Z4374,Z1376,Z1376⟩,⟨(R u74 Z2171 74),Z5505,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2887,(R Z6561 u34 34),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z607 74),Z3825,(R Z7600 u83 83),(R u74 Z607 74)⟩,⟨(R u32 Z1534 32),Z4568,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z5701,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3067,Z6773,Z3067,Z3067⟩⟩,⟨⟨Z998,Z4038,(R Z7744 u34 34),Z998⟩,⟨(R Z1762 u66 66),Z4707,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2453 u103 103),Z5871,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3229,Z7066,Z3229,Z3229⟩⟩,⟨⟨(R u32 Z1212 32),(R Z4222 u103 103),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u70 Z1960 70),Z5368,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2712 113),Z6373,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3433,Z7311,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z3675,Z7533,(R Z377 u6 6)⟩,⟨(R Z1411 u83 83),Z4418,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2203,Z5550,Z2203,Z2203⟩,⟨Z2958,Z6608,Z2958,Z2958⟩⟩,⟨⟨(R Z748 u13 13),Z3859,(R Z7621 u83 83),(R Z748 u13 13)⟩,⟨(R u32 Z1580 32),Z4610,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2329,Z5743,Z2329,Z2329⟩,⟨Z3105,(R Z6809 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R Z1039 u83 83),Z4080,(R Z7760 u34 34),(R Z1039 u83 83)⟩,⟨Z1843,Z4732,Z1843,Z1843⟩,⟨(R u112 Z2482 112),Z6008,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3261,(R Z7101 u83 83),Z3261,Z3261⟩⟩,⟨⟨Z1254,Z4262,Z1254,Z1254⟩,⟨Z1992,Z5402,Z1992,Z1992⟩,⟨Z2768,(R (R Z6410 u34 34) u83 83),Z2768,Z2768⟩,⟨Z3488,Z7344,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u6 6) u10 10) u34 34),Z3533,Z7370,(R (R (R Z61 u6 6) u10 10) u34 34)⟩,⟨(R Z1330 u10 10),Z4308,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),Z5447,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6448 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z518,Z3735,Z7555,Z518⟩,⟨(R u96 Z1456 96),Z4486,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,Z5608,Z2232,Z2232⟩,⟨Z2995,Z6684,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3883,Z7700,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1643 96),(R Z4647 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z5788,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3154,(R Z6846 u34 34),Z3154,Z3154⟩⟩,⟨⟨(R u70 Z1138 70),(R Z4146 u78 78),Z7785,(R u70 Z1138 70)⟩,⟨Z1870,Z5011,Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R Z6241 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,(R Z7133 u34 34),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3596,(R Z7494 u83 83),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1352 74),Z4351,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2139,Z5477,Z2139,Z2139⟩,⟨Z2861,(R Z6536 u34 34),Z2861,Z2861⟩⟩,⟨⟨(R Z587 u10 10),Z3774,(R (R Z7588 u34 34) u83 83),(R Z587 u10 10)⟩,⟨(R u77 Z1508 77),Z4532,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2254 48),Z5665,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3035,Z6740,Z3035,Z3035⟩⟩,⟨⟨Z941,Z3998,Z7732,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4686,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2406 48),Z5855,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3190,Z6872,Z3190,Z3190⟩⟩,⟨⟨Z1184,(R Z4186 u78 78),Z7807,Z1184⟩,⟨Z1932,Z5326,Z1932,Z1932⟩,⟨Z2666,Z6357,Z2666,Z2666⟩,⟨Z3390,Z7156,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z315,Z3653,Z7521,Z315⟩,⟨Z1385,Z4386,Z1385,Z1385⟩,⟨(R u74 Z2178 74),Z5514,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2921 113),Z6576,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),Z3829,(R Z7604 u83 83),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78)⟩,⟨(R u96 Z1549 96),Z4578,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z5719,Z2295,Z2295⟩,⟨Z3080,Z6795,Z3080,Z3080⟩⟩,⟨⟨Z1009,Z4044,(R Z7748 u34 34),Z1009⟩,⟨(R Z1787 u3 3),Z4715,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2469 48),Z5938,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3235,Z7086,Z3235,Z3235⟩⟩,⟨⟨(R u32 Z1219 32),Z4232,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1967,Z5375,Z1967,Z1967⟩,⟨(R u113 Z2724 113),Z6380,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3451,Z7316,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 Z382 70),Z3683,Z7538,(R u70 Z382 70)⟩,⟨(R u32 Z1418 32),Z4430,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,(R Z5565 u103 103),Z2208,Z2208⟩,⟨(R (R Z2967 u50 50) u57 57),Z6624,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z763 77),Z3863,(R Z7628 u83 83),(R u77 Z763 77)⟩,⟨(R u96 Z1600 96),Z4618,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2334 77),Z5748,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3121,(R Z6814 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u21 Z1045 21),Z4098,(R Z7764 u34 34),(R u21 Z1045 21)⟩,⟨Z1848,Z4940,Z1848,Z1848⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6117 u83 83),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7105 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4275,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2001,Z5411,Z2001,Z2001⟩,⟨Z2776,(R Z6414 u83 83),Z2776,Z2776⟩,⟨Z3495,Z7348,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3555,Z7382,Z157⟩,⟨Z1337,Z4315,Z1337,Z1337⟩,⟨Z2084,Z5455,Z2084,Z2084⟩,⟨(R Z2835 u115 115),Z6500,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3758,Z7564,(R (R Z533 u3 3) u9 9)⟩,⟨Z1466,Z4498,Z1466,Z1466⟩,⟨Z2236,Z5624,Z2236,Z2236⟩,⟨Z2999,Z6696,Z2999,Z2999⟩⟩,⟨⟨Z897,Z3919,Z7706,Z897⟩,⟨(R u96 Z1648 96),Z4662,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z5811,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3158,Z6852,Z3158,Z3158⟩⟩,⟨⟨(R Z1143 u85 85),(R (R Z4158 u78 78) u103 103),Z7793,(R Z1143 u85 85)⟩,⟨Z1886,Z5053,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z6256 u34 34),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,Z7138,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3616,(R Z7498 u83 83),(R u1 Z207 1)⟩,⟨Z1362,Z4358,Z1362,Z1362⟩,⟨(R (R Z2162 u10 10) u34 34),Z5489,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2867,(R Z6542 u34 34),Z2867,Z2867⟩⟩,⟨⟨(R u74 Z593 74),Z3799,(R (R Z7592 u34 34) u83 83),(R u74 Z593 74)⟩,⟨(R u32 Z1520 32),Z4542,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z5679,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3049 u115 115),Z6744,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4014,(R Z7736 u34 34),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4694,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),Z5859,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3205,Z6881,Z3205,Z3205⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4194,Z7819,(R (R Z1197 u83 83) u85 85)⟩,⟨Z1951,Z5342,Z1951,Z1951⟩,⟨Z2673,(R Z6362 u34 34),Z2673,Z2673⟩,⟨Z3395,Z7163,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3661,(R Z7525 u34 34),(R Z326 u3 3)⟩,⟨Z1398,Z4398,Z1398,Z1398⟩,⟨(R u74 Z2182 74),Z5528,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u113 Z2930 113),Z6588,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z3842,(R Z7608 u83 83),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1572,Z4584,Z1572,Z1572⟩,⟨Z2312,(R Z5727 u103 103),Z2312,Z2312⟩,⟨Z3088,Z6799,Z3088,Z3088⟩⟩,⟨⟨Z1029,Z4054,(R Z7752 u34 34),Z1029⟩,⟨(R (R Z1812 u103 103) u115 115),Z4720,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u112 Z2474 112),(R Z5978 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3250,Z7090,Z3250,Z3250⟩⟩,⟨⟨(R u96 Z1235 96),Z4243,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1971,(R Z5382 u103 103),Z1971,Z1971⟩,⟨Z2749,Z6388,Z2749,Z2749⟩,⟨Z3456,(R Z7324 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z389,Z3701,Z7542,Z389⟩,⟨(R u32 Z1425 32),Z4446,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z5577,Z2217,Z2217⟩,⟨Z2979,Z6636,Z2979,Z2979⟩⟩,⟨⟨Z767,Z3869,(R Z7688 u34 34),Z767⟩,⟨(R u96 Z1604 96),(R Z4628 u103 103),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z5758,Z2338,Z2338⟩,⟨Z3132,Z6831,Z3132,Z3132⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4110,Z7770,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1856,Z4959,Z1856,Z1856⟩,⟨(R u113 Z2510 113),(R Z6130 u34 34),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7120,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1302,(R Z4283 u103 103),Z1302,Z1302⟩,⟨(R u48 Z2035 48),Z5416,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2782,(R Z6424 u83 83),Z2782,Z2782⟩,⟨Z3501,(R Z7353 u34 34),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3561,Z7393,Z161⟩,⟨(R u74 Z1341 74),Z4326,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5464,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2840,Z6516,Z2840,Z2840⟩⟩,⟨⟨Z545,Z3762,(R Z7580 u83 83),Z545⟩,⟨(R u21 Z1481 21),Z4507,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2240,Z5646,Z2240,Z2240⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z3971,Z7712,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z4668,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R Z5830 u103 103),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3166,Z6859,Z3166,Z3166⟩⟩,⟨⟨(R u21 Z1152 21),(R Z4166 u78 78),Z7799,(R u21 Z1152 21)⟩,⟨(R Z1897 u53 53),(R Z5179 u78 78),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2646,Z6276,Z2646,Z2646⟩,⟨Z3339,Z7143,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),Z3620,Z7513,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨Z1371,Z4364,Z1371,Z1371⟩,⟨Z2167,Z5498,Z2167,Z2167⟩,⟨Z2873,(R Z6552 u34 34),Z2873,Z2873⟩⟩,⟨⟨Z600,Z3820,(R (R Z7596 u34 34) u83 83),Z600⟩,⟨(R u32 Z1530 32),Z4551,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z5692,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3054,(R Z6766 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z992,Z4028,(R Z7740 u34 34),Z992⟩,⟨Z1752,Z4699,Z1752,Z1752⟩,⟨(R u112 Z2431 112),Z5866,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3210,(R Z7058 u34 34),Z3210,Z3210⟩⟩,⟨⟨(R u32 Z1203 32),Z4210,Z7852,(R u32 Z1203 32)⟩,⟨Z1956,Z5352,Z1956,Z1956⟩,⟨(R Z2677 u115 115),Z6366,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3427,Z7172,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z3668,(R Z7529 u34 34),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R Z1407 u83 83),Z4407,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2192,Z5540,Z2192,Z2192⟩,⟨(R u113 Z2937 113),Z6600,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3854,(R Z7616 u83 83),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1576 32),Z4598,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u13 13),Z5737,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3100,Z6803,Z3100,Z3100⟩⟩,⟨⟨Z1035,Z4066,(R Z7756 u34 34),Z1035⟩,⟨Z1824,Z4726,Z1824,Z1824⟩,⟨(R u112 Z2478 112),(R Z5991 u34 34),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3254,(R (R Z7097 u34 34) u83 83),Z3254,Z3254⟩⟩,⟨⟨(R u96 Z1242 96),Z4254,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1988,Z5389,Z1988,Z1988⟩,⟨(R (R Z2756 u50 50) u53 53),Z6400,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3463,(R Z7328 u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z404,Z3707,Z7547,Z404⟩,⟨(R u32 Z1432 32),Z4462,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,Z5585,Z2224,Z2224⟩,⟨Z2985,Z6656,Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3874,(R Z7692 u34 34),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),(R Z4635 u103 103),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z5778,Z2342,Z2342⟩,⟨Z3137,Z6835,Z3137,Z3137⟩⟩,⟨⟨(R u21 Z1099 21),(R Z4122 u78 78),Z7774,(R u21 Z1099 21)⟩,⟨Z1860,Z4981,Z1860,Z1860⟩,⟨(R u113 Z2518 113),Z6140,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩,⟨⟨Z1307,Z4295,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z5433,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2786,(R Z6428 u83 83),Z2786,Z2786⟩,⟨Z3510,(R Z7357 u34 34),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3522,Z7363,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1316,Z4303,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z5442,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2807,(R Z6436 u83 83),Z2807,Z2807⟩⟩,⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),Z3719,Z7552,(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78)⟩,⟨(R u96 Z1450 96),Z4478,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z5602,Z2229,Z2229⟩,⟨Z2992,Z6672,Z2992,Z2992⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3880,Z7697,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),(R Z4643 u103 103),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z5785,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3151,(R Z6842 u34 34),Z3151,Z3151⟩⟩,⟨⟨(R u70 Z1133 70),(R Z4134 u78 78),Z7779,(R u70 Z1133 70)⟩,⟨Z1867,Z4997,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6160,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3323,(R Z7130 u34 34),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z187,Z3589,(R (R Z7491 u34 34) u83 83),Z187⟩,⟨(R u74 Z1349 74),Z4346,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2134 u73 73),Z5474,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2852,Z6532,Z2852,Z2852⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3769,(R Z7585 u83 83),(R (R Z562 u67 67) u73 73)⟩,⟨(R u77 Z1502 77),Z4519,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2248 48),Z5658,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6737,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z932 u66 66),Z3986,Z7721,(R Z932 u66 66)⟩,⟨(R u96 Z1658 96),Z4678,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z5848,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3182,Z6867,Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4178 u78 78),Z7804,(R u21 Z1164 21)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5192 u78 78),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6350 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3384,Z7150,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z308,Z3649,Z7518,Z308⟩,⟨Z1377,Z4378,Z1377,Z1377⟩,⟨(R u74 Z2172 74),Z5506,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2890,(R Z6564 u34 34),Z2890,Z2890⟩⟩,⟨⟨Z611,Z3826,(R Z7601 u83 83),Z611⟩,⟨(R u32 Z1535 32),Z4570,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z5703,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3075,Z6775,Z3075,Z3075⟩⟩,⟨⟨Z999,Z4039,(R Z7745 u34 34),Z999⟩,⟨(R Z1763 u66 66),Z4710,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2456 48),Z5872,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3232,(R Z7082 u83 83),Z3232,Z3232⟩⟩,⟨⟨(R u32 Z1215 32),(R Z4224 u103 103),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1962,Z5371,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6376,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3434,Z7313,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z378,Z3677,Z7535,Z378⟩,⟨(R Z1412 u83 83),Z4419,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2204,(R Z5562 u103 103),Z2204,Z2204⟩,⟨Z2959,Z6612,Z2959,Z2959⟩⟩,⟨⟨Z749,Z3860,(R Z7623 u83 83),Z749⟩,⟨(R u32 Z1581 32),Z4611,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2331 77),Z5744,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3108,(R Z6811 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R Z1040 u83 83),Z4082,(R Z7761 u34 34),(R Z1040 u83 83)⟩,⟨Z1845,Z4768,Z1845,Z1845⟩,⟨(R u112 Z2484 112),Z6016,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3262,(R Z7102 u83 83),Z3262,Z3262⟩⟩,⟨⟨Z1255,Z4266,Z1255,Z1255⟩,⟨Z1993,Z5403,Z1993,Z1993⟩,⟨Z2771,(R (R Z6411 u34 34) u83 83),Z2771,Z2771⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3536,Z7371,Z141⟩,⟨(R Z1333 u10 10),Z4310,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),Z5449,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6493 u34 34),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z3739,Z7557,Z519⟩,⟨(R u96 Z1457 96),Z4490,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z5611,Z2233,Z2233⟩,⟨Z2996,Z6688,Z2996,Z2996⟩⟩,⟨⟨Z883,Z3884,Z7701,Z883⟩,⟨(R u96 Z1644 96),(R Z4648 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z5792 u103 103),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3155,(R Z6847 u34 34),Z3155,Z3155⟩⟩,⟨⟨Z1139,(R Z4150 u78 78),Z7787,Z1139⟩,⟨Z1871,Z5014,Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R Z6243 u83 83),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,(R Z7135 u34 34),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3613,(R Z7495 u83 83),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z4352,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2157 u34 34),Z5478,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2864,(R Z6538 u34 34),Z2864,Z2864⟩⟩,⟨⟨(R Z588 u10 10),Z3793,(R (R Z7589 u34 34) u83 83),(R Z588 u10 10)⟩,⟨(R u77 Z1511 77),Z4534,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2255 48),Z5666,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3044,Z6741,Z3044,Z3044⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4002,(R Z7733 u34 34),(R (R Z958 u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2407 48),Z5856,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3191,Z6873,Z3191,Z3191⟩⟩,⟨⟨Z1194,(R Z4187 u78 78),Z7808,Z1194⟩,⟨(R (R Z1946 u6 6) u34 34),Z5328,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3392,Z7158,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z320,Z3654,(R Z7522 u34 34),Z320⟩,⟨Z1389,(R Z4390 u103 103),Z1389,Z1389⟩,⟨Z2179,Z5518,Z2179,Z2179⟩,⟨(R u113 Z2924 113),Z6577,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),Z3830,(R Z7605 u83 83),(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78)⟩,⟨(R u96 Z1556 96),Z4579,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2300,Z5721,Z2300,Z2300⟩,⟨Z3081,(R Z6796 u34 34),Z3081,Z3081⟩⟩,⟨⟨Z1014,Z4046,(R Z7749 u34 34),Z1014⟩,⟨(R (R Z1788 u3 3) u51 51),Z4716,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),Z5946,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3236,Z7087,Z3236,Z3236⟩⟩,⟨⟨(R u32 Z1221 32),Z4234,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u70 Z1968 70),Z5376,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R Z2731 u85 85),Z6384,(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3452,Z7318,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 Z383 70),Z3684,Z7539,(R u70 Z383 70)⟩,⟨(R u32 Z1419 32),Z4434,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z5569,Z2209,Z2209⟩,⟨(R (R Z2968 u50 50) u57 57),Z6628,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z764 77),Z3864,(R Z7629 u83 83),(R u77 Z764 77)⟩,⟨(R u96 Z1601 96),Z4619,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,Z5750,Z2335,Z2335⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6816 u83 83),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u21 Z1056 21),Z4100,(R Z7765 u34 34),(R u21 Z1056 21)⟩,⟨Z1850,Z4946,Z1850,Z1850⟩,⟨(R u113 Z2507 113),(R Z6119 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7106 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4278,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2002,Z5412,Z2002,Z2002⟩,⟨Z2779,(R Z6415 u83 83),Z2779,Z2779⟩,⟨Z3496,Z7349,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3557,Z7384,Z158⟩,⟨Z1338,Z4316,Z1338,Z1338⟩,⟨(R Z2105 u9 9),Z5459,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z2836 u103 103) u115 115),Z6504,(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3759,Z7566,(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1471 21),Z4499,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2237,Z5637,Z2237,Z2237⟩,⟨Z3005,Z6700,Z3005,Z3005⟩⟩,⟨⟨Z900,Z3927,Z7707,Z900⟩,⟨(R u96 Z1649 96),Z4663,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z5814,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3163,Z6856,Z3163,Z3163⟩⟩,⟨⟨Z1148,(R (R Z4160 u78 78) u103 103),Z7796,Z1148⟩,⟨(R Z1892 u53 53),Z5056,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u113 Z2558 113),Z6258,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,Z7139,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3617,(R Z7499 u83 83),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1364,Z4359,Z1364,Z1364⟩,⟨Z2164,Z5493,Z2164,Z2164⟩,⟨Z2869,(R Z6543 u34 34),Z2869,Z2869⟩⟩,⟨⟨(R u74 Z594 74),Z3800,(R (R Z7593 u34 34) u83 83),(R u74 Z594 74)⟩,⟨(R u32 Z1521 32),Z4546,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),(R Z5681 u103 103),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3050 u115 115),Z6746,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z989,(R Z4018 u103 103),(R Z7737 u34 34),Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4695,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),Z5862,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3206,Z7054,Z3206,Z3206⟩⟩,⟨⟨(R Z1198 u85 85),Z4198,Z7828,(R Z1198 u85 85)⟩,⟨Z1953,Z5343,Z1953,Z1953⟩,⟨Z2674,(R Z6363 u34 34),Z2674,Z2674⟩,⟨Z3397,Z7167,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z334,Z3663,(R Z7526 u34 34),Z334⟩,⟨Z1399,Z4400,Z1399,Z1399⟩,⟨Z2183,Z5529,Z2183,Z2183⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z692 u6 6) u10 10) u13 13),Z3847,(R Z7612 u83 83),(R (R (R Z692 u6 6) u10 10) u13 13)⟩,⟨(R u32 Z1573 32),Z4586,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2316,(R Z5728 u103 103),Z2316,Z2316⟩,⟨Z3092,Z6800,Z3092,Z3092⟩⟩,⟨⟨Z1030,Z4058,(R Z7753 u34 34),Z1030⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z4722,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2475 112),(R Z5980 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3251,Z7091,Z3251,Z3251⟩⟩,⟨⟨(R u96 Z1236 96),Z4246,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1978,Z5383,Z1978,Z1978⟩,⟨Z2750,Z6393,Z2750,Z2750⟩,⟨Z3458,(R Z7325 u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 Z391 70),Z3703,Z7544,(R u70 Z391 70)⟩,⟨(R u32 Z1426 32),Z4450,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z5580,Z2218,Z2218⟩,⟨Z2982,Z6640,Z2982,Z2982⟩⟩,⟨⟨Z769,Z3870,(R Z7689 u34 34),Z769⟩,⟨(R u96 Z1605 96),(R Z4630 u103 103),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2339 77),Z5759,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3133,Z6832,Z3133,Z3133⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4114,Z7771,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1857,Z4960,Z1857,Z1857⟩,⟨(R u113 Z2515 113),(R Z6131 u34 34),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7121,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1304 u73 73),Z4290,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2038 48),Z5417,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2783,(R Z6425 u83 83),Z2783,Z2783⟩,⟨Z3503,(R Z7354 u34 34),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3563,Z7394,(R Z164 u3 3)⟩,⟨Z1342,Z4330,Z1342,Z1342⟩,⟨Z2110,Z5466,Z2110,Z2110⟩,⟨Z2841,Z6520,Z2841,Z2841⟩⟩,⟨⟨Z548,Z3763,(R Z7581 u83 83),Z548⟩,⟨(R u21 Z1484 21),Z4510,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2241,Z5653,Z2241,Z2241⟩,⟨(R (R Z3020 u51 51) u57 57),Z6712,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z3974,Z7713,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z4670,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R Z5831 u103 103),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3167,Z6863,Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1159 21),(R Z4168 u78 78),Z7800,(R u21 Z1159 21)⟩,⟨Z1905,(R Z5181 u78 78),Z1905,Z1905⟩,⟨Z2647,Z6280,Z2647,Z2647⟩,⟨Z3351,Z7145,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3642,Z7514,(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1373,Z4366,Z1373,Z1373⟩,⟨Z2168,Z5500,Z2168,Z2168⟩,⟨Z2876,(R Z6553 u34 34),Z2876,Z2876⟩⟩,⟨⟨Z601,Z3821,(R Z7597 u83 83),Z601⟩,⟨(R u32 Z1531 32),(R Z4558 u103 103),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z5693,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3060,Z6768,Z3060,Z3060⟩⟩,⟨⟨Z993,Z4030,(R Z7741 u34 34),Z993⟩,⟨Z1759,Z4702,Z1759,Z1759⟩,⟨(R u112 Z2433 112),Z5867,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z1206 32),Z4212,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u70 Z1957 70),Z5353,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R Z2678 u115 115),Z6367,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3428,(R Z7307 u83 83),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),Z3670,(R Z7530 u34 34),(R (R Z351 u67 67) u103 103)⟩,⟨(R Z1408 u83 83),Z4410,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2197,Z5541,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6601,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,Z3855,(R Z7618 u83 83),Z724⟩,⟨(R u32 Z1577 32),Z4600,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,Z5738,Z2326,Z2326⟩,⟨Z3101,Z6804,Z3101,Z3101⟩⟩,⟨⟨(R Z1036 u83 83),Z4068,(R Z7757 u34 34),(R Z1036 u83 83)⟩,⟨Z1828,Z4727,Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R Z5992 u34 34),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3255,(R Z7098 u83 83),Z3255,Z3255⟩⟩,⟨⟨(R u96 Z1244 96),Z4255,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1989,(R Z5391 u103 103),Z1989,Z1989⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6405 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3464,(R Z7329 u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3708,Z7548,(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z4463,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z5587,Z2225,Z2225⟩,⟨Z2987,Z6660,Z2987,Z2987⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3875,(R Z7693 u34 34),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,(R Z4638 u103 103),Z1624,Z1624⟩,⟨Z2348,Z5781,Z2348,Z2348⟩,⟨Z3138,Z6837,Z3138,Z3138⟩⟩,⟨⟨(R u21 Z1100 21),(R Z4124 u78 78),Z7775,(R u21 Z1100 21)⟩,⟨Z1863,Z4985,Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z6148,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,Z7126,Z3319,Z3319⟩⟩,⟨⟨Z1309,Z4296,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z5434,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2787,(R Z6429 u83 83),Z2787,Z2787⟩,⟨Z3515,(R Z7358 u34 34),Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42104 ok42104)
