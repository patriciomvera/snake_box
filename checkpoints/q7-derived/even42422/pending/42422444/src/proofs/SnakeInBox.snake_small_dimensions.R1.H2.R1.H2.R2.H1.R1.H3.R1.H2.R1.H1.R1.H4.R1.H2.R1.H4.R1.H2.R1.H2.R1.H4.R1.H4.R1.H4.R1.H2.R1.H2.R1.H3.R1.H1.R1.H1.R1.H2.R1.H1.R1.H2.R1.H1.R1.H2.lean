import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s11241 : Store4 := (node (node (node (node (node (lf 1335429) (lf 14967070923) (lf 1116991674574110772) (lf 1335429)) (node (lf 14631256222) (lf 132507192074449) (lf 7305658328797149446158) (lf 14631256222)) (node (lf 172631513350203) (lf 14093884496544902398014) (lf 172631513350203) (lf 172631513350203)) (node (lf 15705260235) (lf 3539327) (lf 15705260235) (lf 15705260235))) (node (node (lf 13758603409) (lf 14967038111) (lf 1080976071694614604) (lf 13758603409)) (node (lf 1384489) (lf 139104664461525) (lf 1359910) (lf 1384489)) (node (lf 12819325087) (lf 3522847) (lf 12819325087) (lf 12819325087)) (node (lf 5436465169) (lf 918823944382414872) (lf 5436465169) (lf 5436465169))) (node (node (lf 149538950225928) (lf 66528037642313) (lf 1144050655733727352) (lf 149538950225928)) (node (lf 855780697969049742) (lf 139654554370230) (lf 135255903092846) (lf 855780697969049742)) (node (lf 178126521434181) (lf 3293511) (lf 178126521434181) (lf 178126521434181)) (node (lf 134154915848388) (lf 918823944785068062) (lf 134154915848388) (lf 134154915848388))) (node (node (lf 12215107736) (lf 1024113) (lf 8560036922513145774088) (lf 12215107736)) (node (lf 16577388711) (lf 69827377979451) (lf 8781695123058330501190) (lf 16577388711)) (node (lf 99135754527527676485877768) (lf 3309923) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 5973401625) (lf 1134999476013858856) (lf 5973401625) (lf 5973401625)))) (node (node (node (lf 1613957) (lf 6241869901) (lf 100066497511478) (lf 1613957)) (node (lf 1288081174635470862) (lf 1085498367650955440) (lf 9076545759876487626766) (lf 1288081174635470862)) (node (lf 12685107381) (lf 140204578824383) (lf 12685107381) (lf 12685107381)) (node (lf 14027432133) (lf 783715955024183312) (lf 14027432133) (lf 14027432133))) (node (node (lf 13691486340) (lf 1827025) (lf 138549404860494) (lf 13691486340)) (node (lf 828759099802173576) (lf 2023543) (lf 1605700) (lf 828759099802173576)) (node (lf 12819226783) (lf 3359031) (lf 12819226783) (lf 12819226783)) (node (lf 14027432081) (lf 1080953530968047640) (lf 14027432081) (lf 14027432081))) (node (node (lf 14027202705) (lf 1621357445551554600) (lf 7305550239107557474312) (lf 14027202705)) (node (lf 11879702697) (lf 136905775554793) (lf 8781695105466144456742) (lf 11879702697)) (node (lf 1026937276696404100) (lf 3244363) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14564384967) (lf 1080953531370700830) (lf 14564384967) (lf 14564384967))) (node (node (lf 1261056277933662216) (lf 69826572574799) (lf 130851011411976) (lf 1261056277933662216)) (node (lf 3825655833) (lf 1144052860663447770) (lf 3825655833) (lf 3825655833)) (node (lf 128106595131529) (lf 3482023) (lf 128106595131529) (lf 128106595131529)) (node (lf 16711885015) (lf 900815593925050414) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 40134926016521) (lf 6376054863) (lf 900822190994817082) (lf 40134926016521)) (node (lf 12819095695) (lf 8255365235) (lf 130851414065166) (lf 12819095695)) (node (lf 16980091061) (lf 3318163) (lf 16980091061) (lf 16980091061)) (node (lf 61028197556239) (lf 89619861979152) (lf 61028197556239) (lf 61028197556239))) (node (node (lf 43433863553039) (lf 1925349) (lf 1117010366271782998) (lf 43433863553039)) (node (lf 483375) (lf 69826975031351) (lf 1949806) (lf 483375)) (node (lf 1564861) (lf 3473729) (lf 1564861) (lf 1564861)) (node (lf 1080978823225868432) (lf 810737553593761820) (lf 1080978823225868432) (lf 1080978823225868432))) (node (node (lf 3557007385) (lf 136904835670185) (lf 1114120) (lf 3557007385)) (node (lf 16174686377) (lf 136905775325369) (lf 127556637229126) (lf 16174686377)) (node (lf 179226167328839) (lf 3473751) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827031) (lf 837761900606865448) (lf 1827031) (lf 1827031))) (node (node (lf 118759605084296) (lf 1648386740299874350) (lf 91268994875406) (lf 118759605084296)) (node (lf 12416639145) (lf 1711436586065756252) (lf 12416639145) (lf 12416639145)) (node (lf 8560262142083443769480) (lf 3187075) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 14564368537) (lf 1080959579020197934) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 756688309946753156) (lf 14967070935) (lf 1080973872671359048) (lf 756688309946753156)) (node (lf 161631296618535) (lf 66528305913909) (lf 8560181040999756775438) (lf 161631296618535)) (node (lf 4228309023) (lf 3457297) (lf 4228309023) (lf 4228309023)) (node (lf 1712209) (lf 810737553325326360) (lf 1712209) (lf 1712209))) (node (node (lf 11678122127) (lf 16443580645) (lf 1117024659922944112) (lf 11678122127)) (node (lf 7449468967) (lf 140204310192311) (lf 127556503011396) (lf 7449468967)) (node (lf 1548465) (lf 3293509) (lf 1548465) (lf 1548465)) (node (lf 1744981) (lf 963859940924637212) (lf 1744981) (lf 1744981))) (node (node (lf 12282224793) (lf 1117020815994978472) (lf 127552476479496) (lf 12282224793)) (node (lf 16376103093) (lf 1121531563521802424) (lf 135255903092846) (lf 16376103093)) (node (lf 57729259987013) (lf 3473761) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577716439) (lf 963862690173468712) (lf 16577716439) (lf 16577716439))) (node (node (lf 14698373279) (lf 131957436268718) (lf 127552879132686) (lf 14698373279)) (node (lf 16711622837) (lf 16980590780) (lf 16711622837) (lf 16711622837)) (node (lf 181425459003467) (lf 3359103) (lf 181425459003467) (lf 181425459003467)) (node (lf 1794139) (lf 900818892459933748) (lf 1794139) (lf 1794139))))) (node (node (node (node (lf 1327236) (lf 16846119115) (lf 1135006073083625524) (lf 1327236)) (node (lf 1548445) (lf 132507191877809) (lf 7453232281387094294542) (lf 1548445)) (node (lf 16845873339) (lf 14093884496544365527102) (lf 16845873339) (lf 16845873339)) (node (lf 1679437) (lf 734170311808974864) (lf 1679437) (lf 1679437))) (node (node (lf 13758603397) (lf 17114587295) (lf 1135019267223158860) (lf 13758603397)) (node (lf 57727112241161) (lf 1135043461982748884) (lf 107763280150566) (lf 57727112241161)) (node (lf 12819292335) (lf 3211559) (lf 12819292335) (lf 12819292335)) (node (lf 7583965257) (lf 89620398850072) (lf 7583965257) (lf 7583965257))) (node (node (lf 14026940559) (lf 66528037642281) (lf 78074452492296) (lf 14026940559)) (node (lf 1071961176731410598) (lf 13872496543863466164312) (lf 130853024677926) (lf 1071961176731410598)) (node (lf 178126521466949) (lf 3342663) (lf 178126521466949) (lf 178126521466949)) (node (lf 1761367) (lf 89620801503262) (lf 1761367) (lf 1761367))) (node (node (lf 14362591384) (lf 925773) (lf 107761266884616) (lf 14362591384)) (node (lf 1107989974287311014) (lf 140204713140443) (lf 8781695125257353756746) (lf 1107989974287311014)) (node (lf 128107132035271) (lf 3211625) (lf 128107132035271) (lf 128107132035271)) (node (lf 8120901657) (lf 1144006675268616232) (lf 8120901657) (lf 8120901657)))) (node (node (node (lf 1122313) (lf 8389369941) (lf 963870386754863158) (lf 1122313)) (node (lf 1302671) (lf 132506722107568) (lf 9224119712466432475150) (lf 1302671)) (node (lf 12685107357) (lf 1148555360443547838) (lf 12685107357) (lf 12685107357)) (node (lf 114362968260804) (lf 810737552788455440) (lf 114362968260804) (lf 114362968260804))) (node (node (lf 1171471) (lf 1777873) (lf 139648916504654) (lf 1171471)) (node (lf 1044936280432255142) (lf 69827109511255) (lf 1622086) (lf 1044936280432255142)) (node (lf 17114325167) (lf 3391803) (lf 17114325167) (lf 17114325167)) (node (lf 16174948553) (lf 1116982327987077144) (lf 16174948553) (lf 16174948553))) (node (node (lf 114910844559497) (lf 136904835899561) (lf 7453124191697502322696) (lf 114910844559497)) (node (lf 11879702673) (lf 136905775554777) (lf 108864805060676) (lf 11879702673)) (node (lf 47834058006599) (lf 3293515) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577667287) (lf 783718705078321192) (lf 16577667287) (lf 16577667287))) (node (node (lf 12416393353) (lf 69826572574767) (lf 8781532959386884407304) (lf 12416393353)) (node (lf 3825639465) (lf 1144052860663447738) (lf 3825639465) (lf 3825639465)) (node (lf 128107132035209) (lf 3252619) (lf 128107132035209) (lf 128107132035209)) (node (lf 14564384921) (lf 918829992434565166) (lf 14564384921) (lf 14564384921)))) (node (node (node (lf 40134926082057) (lf 8523604055) (lf 1116994973108994106) (lf 40134926082057)) (node (lf 14966579343) (lf 2007157) (lf 134149948997646) (lf 14966579343)) (node (lf 16980091037) (lf 3350935) (lf 16980091037) (lf 16980091037)) (node (lf 61028197523471) (lf 734172511369134104) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 43433863667727) (lf 1876131) (lf 1135024764781297750) (lf 43433863667727)) (node (lf 19998916654) (lf 140204444672215) (lf 1998964) (lf 19998916654)) (node (lf 1564857) (lf 3506497) (lf 1564857) (lf 1564857)) (node (lf 1753300) (lf 900809546141335580) (lf 1753300) (lf 1753300))) (node (node (lf 5704491033) (lf 1117024664621449416) (lf 107761266884616) (lf 5704491033)) (node (lf 16174686353) (lf 136905641238713) (lf 130855172161606) (lf 16174686353)) (node (lf 1638599) (lf 3391835) (lf 1638599) (lf 1638599)) (node (lf 1761479) (lf 900812295390167080) (lf 1761479) (lf 1761479))) (node (node (lf 12550660253) (lf 140203907735727) (lf 1163278) (lf 12550660253)) (node (lf 12416639129) (lf 139105067245757) (lf 12416639129) (lf 12416639129)) (node (lf 1663051) (lf 3219847) (lf 1663051) (lf 1663051)) (node (lf 16711885001) (lf 1116988376039227438) (lf 16711885001) (lf 16711885001)))) (node (node (node (lf 900803498022609028) (lf 17114587355) (lf 1117002669690388552) (lf 900803498022609028)) (node (lf 161631833538599) (lf 68727329169461) (lf 8781541969884674048014) (lf 161631833538599)) (node (lf 8523341855) (lf 3490073) (lf 8523341855) (lf 8523341855)) (node (lf 5436465229) (lf 819744752580083736) (lf 5436465229) (lf 5436465229))) (node (node (lf 11678236815) (lf 15638241477) (lf 1135039058432458864) (lf 11678236815)) (node (lf 7449468943) (lf 139654621749462) (lf 127556637229126) (lf 7449468943)) (node (lf 1515697) (lf 3162439) (lf 1515697) (lf 1515697)) (node (lf 14564368581) (lf 756694358199435294) (lf 14564368581) (lf 14564368581))) (node (node (lf 14429708441) (lf 16846282987) (lf 130851011411976) (lf 14429708441)) (node (lf 1499191) (lf 1121531562716496056) (lf 135256305746036) (lf 1499191)) (node (lf 40136939708425) (lf 3514795) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577650887) (lf 981877088682983464) (lf 16577650887) (lf 16577650887))) (node (node (lf 12483543196) (lf 139654017663150) (lf 130851414065166) (lf 12483543196)) (node (lf 12416524441) (lf 16980541628) (lf 12416524441) (lf 12416524441)) (node (lf 181425459019851) (lf 3383707) (lf 181425459019851) (lf 181425459019851)) (node (lf 12765696389844770185290) (lf 98966985883700) (lf 12765696389844770185290) (lf 12765696389844770185290))))) (node (node (node (node (lf 1122437) (lf 1794251) (lf 1144013272338382900) (lf 1122437)) (node (lf 157236471259150) (lf 132507124957392) (lf 8560036925811680657422) (lf 157236471259150)) (node (lf 16845889723) (lf 140204578889967) (lf 16845889723) (lf 16845889723)) (node (lf 5167996997) (lf 734173610343907344) (lf 5167996997) (lf 5167996997))) (node (node (lf 10470162564) (lf 1585318752055656528) (lf 1144026466477916236) (lf 10470162564)) (node (lf 128104984289417) (lf 1135043461982748852) (lf 127554489745446) (lf 128104984289417)) (node (lf 12819292319) (lf 3326247) (lf 12819292319) (lf 12819292319)) (node (lf 14027432137) (lf 954852741401444376) (lf 14027432137) (lf 14027432137))) (node (node (lf 114908697059465) (lf 62129453998121) (lf 78074452492296) (lf 114908697059465)) (node (lf 1071953480082833550) (lf 13872496543862660726840) (lf 134151559610406) (lf 1071953480082833550)) (node (lf 117111747322053) (lf 3457353) (lf 117111747322053) (lf 117111747322053)) (node (lf 12618104422856315822150) (lf 963859941058854942) (lf 12618104422856315822150) (lf 12618104422856315822150))) (node (node (lf 14362787992) (lf 1024077) (lf 108860778528776) (lf 14362787992)) (node (lf 1515577) (lf 140204713140411) (lf 1515577) (lf 1515577)) (node (lf 128107132035269) (lf 3244399) (lf 128107132035269) (lf 128107132035269)) (node (lf 14564384981) (lf 810743601377476654) (lf 14564384981) (lf 14564384981)))) (node (node (node (lf 22541666230281) (lf 1826911) (lf 1116992774085738550) (lf 22541666230281)) (node (lf 1564831) (lf 7986913395) (lf 108861181181966) (lf 1564831)) (node (lf 16980091067) (lf 1148555359906676926) (lf 16980091067) (lf 16980091067)) (node (lf 61028197556295) (lf 819744752043212816) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 25840603766799) (lf 14899937488) (lf 1117009266760155220) (lf 25840603766799)) (node (lf 1044931881915957384) (lf 69827109511223) (lf 1654858) (lf 1044931881915957384)) (node (lf 17114325151) (lf 3375425) (lf 17114325151) (lf 17114325151)) (node (lf 14027399313) (lf 1134996726496591896) (lf 14027399313) (lf 14027399313))) (node (node (lf 936845489248256136) (lf 136905372803273) (lf 8559928836122088685576) (lf 936845489248256136)) (node (lf 16174686383) (lf 136905775456473) (lf 127556503011396) (lf 16174686383)) (node (lf 179225630408775) (lf 3408207) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038151) (lf 810740302842593320) (lf 14967038151) (lf 14967038151))) (node (node (lf 14563877001) (lf 62129856700463) (lf 8781541966586139164680) (lf 14563877001)) (node (lf 8120639513) (lf 1135045110511911098) (lf 8120639513) (lf 8120639513)) (node (lf 8560226109437932765320) (lf 3473785) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 14564368585) (lf 95668451000366) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 92919001391241) (lf 6375989279) (lf 918844286085726280) (lf 92919001391241)) (node (lf 1368227) (lf 68727597867093) (lf 8560172033800502018062) (lf 1368227)) (node (lf 4228341815) (lf 3482023) (lf 4228341815) (lf 4228341815)) (node (lf 100949364644900102929465358) (lf 756694357796782104) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 96217938927759) (lf 1925283) (lf 1144031964036055126) (lf 96217938927759)) (node (lf 1433647) (lf 140204444672183) (lf 2015350) (lf 1433647)) (node (lf 1564849) (lf 3178821) (lf 1564849) (lf 1564849)) (node (lf 1786068) (lf 89620667285532) (lf 1786068) (lf 1786068))) (node (node (lf 5704687641) (lf 1117024664621449384) (lf 108860778528776) (lf 5704687641)) (node (lf 12617973941) (lf 136905641107641) (lf 134153707094086) (lf 12617973941)) (node (lf 1753287) (lf 3318163) (lf 1753287) (lf 1753287)) (node (lf 2023639) (lf 918826693899681832) (lf 2023639) (lf 2023639))) (node (node (lf 14698143901) (lf 139654084813034) (lf 108861181181966) (lf 14698143901)) (node (lf 16711622839) (lf 16980590836) (lf 16711622839) (lf 16711622839)) (node (lf 50033081294923) (lf 3375485) (lf 50033081294923) (lf 50033081294923)) (node (lf 14564270233) (lf 1144009973803499566) (lf 14564270233) (lf 14564270233)))) (node (node (node (lf 900812294115631236) (lf 14967070879) (lf 1135017068199903304) (lf 900812294115631236)) (node (lf 100617059377319) (lf 139104933028053) (lf 8560199055398266290190) (lf 100617059377319)) (node (lf 12819325111) (lf 3473695) (lf 12819325111) (lf 12819325111)) (node (lf 5436465225) (lf 837759151089598488) (lf 5436465225) (lf 5436465225))) (node (node (lf 1187857) (lf 16443547845) (lf 1144046257687216240) (lf 1187857)) (node (lf 131403519221903) (lf 139654621749430) (lf 130855172161606) (lf 131403519221903)) (node (lf 104466222612656) (lf 3211591) (lf 104466222612656) (lf 104466222612656)) (node (lf 16443449557) (lf 783715955963707422) (lf 16443449557) (lf 16443449557))) (node (node (lf 14429905049) (lf 16040943819) (lf 91268592222216) (lf 14429905049)) (node (lf 1396180759832100919) (lf 1121530463204868280) (lf 8560199086184591867974) (lf 1396180759832100919)) (node (lf 57729259986953) (lf 3195235) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777753) (lf 1080956280485314600) (lf 1777753) (lf 1777753))) (node (node (lf 14631026844) (lf 7584211049) (lf 91268994875406) (lf 14631026844)) (node (lf 16711622825) (lf 69827243729007) (lf 16711622825) (lf 16711622825)) (node (lf 14631403723) (lf 3473791) (lf 14631403723) (lf 14631403723)) (node (lf 16846151899) (lf 954862087988478004) (lf 16846151899) (lf 16846151899))))) (node (node (node (node (lf 13221568645) (lf 2056411) (lf 900819991971561526) (lf 13221568645)) (node (lf 1288081174635470862) (lf 132507124760752) (lf 8781397854696597929998) (lf 1288081174635470862)) (node (lf 137451705696443) (lf 140204578889951) (lf 137451705696443) (lf 137451705696443)) (node (lf 14027432139) (lf 756694357259911184) (lf 14027432139) (lf 14027432139))) (node (node (lf 13691388036) (lf 1827033) (lf 131952334995534) (lf 13691388036)) (node (lf 128105521160329) (lf 1117027413064843444) (lf 130853024677926) (lf 128105521160329)) (node (lf 17114325175) (lf 3244331) (lf 17114325175) (lf 17114325175)) (node (lf 16174948557) (lf 963859940656201752) (lf 16174948557) (lf 16174948557))) (node (node (lf 14026940553) (lf 66527500509225) (lf 7231763262812585050120) (lf 14026940553)) (node (lf 1071961176664227982) (lf 13872496542763149099064) (lf 8781532975879558823974) (lf 1071961176664227982)) (node (lf 1026932878649892996) (lf 3195211) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1777879) (lf 981874339568369694) (lf 1777879) (lf 1777879))) (node (node (lf 14362787998) (lf 1957999) (lf 127552476479496) (lf 14362787998)) (node (lf 3825655861) (lf 140204578660539) (lf 3825655861) (lf 3825655861)) (node (lf 114912455598217) (lf 3457393) (lf 114912455598217) (lf 114912455598217)) (node (lf 14564384969) (lf 819750800632234030) (lf 14564384969) (lf 14564384969)))) (node (node (node (lf 40133852274697) (lf 6376087631) (lf 1144014371850010678) (lf 40133852274697)) (node (lf 1826975) (lf 8255348851) (lf 111060204470286) (lf 1826975)) (node (lf 12685058205) (lf 1148553160883421374) (lf 12685058205) (lf 12685058205)) (node (lf 43435743043599) (lf 900809545336029200) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 43432789811215) (lf 2900082) (lf 1135023665269669972) (lf 43432789811215)) (node (lf 1044936279962468488) (lf 66528440148023) (lf 1900648) (lf 1044936279962468488)) (node (lf 21475344440) (lf 3408193) (lf 21475344440) (lf 21475344440)) (node (lf 16174948497) (lf 1144003925751349272) (lf 16174948497) (lf 16174948497))) (node (node (lf 434201) (lf 136905372803241) (lf 8781289765007005958152) (lf 434201)) (node (lf 11879653521) (lf 136905775456441) (lf 111063962566726) (lf 11879653521)) (node (lf 179226167279687) (lf 3457359) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577716439) (lf 819747502097350696) (lf 16577716439) (lf 16577716439))) (node (node (lf 14564139161) (lf 69826438094895) (lf 8781559980984648679432) (lf 14564139161)) (node (lf 12416639157) (lf 1144052309766652090) (lf 12416639157) (lf 12416639157)) (node (lf 8560262138234951729288) (lf 3506553) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16711885013) (lf 963865988708352046) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 110511187435657) (lf 8523603999) (lf 109962102161480) (lf 110511187435657)) (node (lf 30239724216359) (lf 68727597867061) (lf 8781532962685419290638) (lf 30239724216359)) (node (lf 4228341807) (lf 3547567) (lf 4228341807) (lf 4228341807)) (node (lf 100949364644900102929432590) (lf 783715955561054232) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 10604380303) (lf 15705342114) (lf 1144034163059310682) (lf 10604380303)) (node (lf 3154436111) (lf 136905775308983) (lf 2048122) (lf 3154436111)) (node (lf 1548473) (lf 3195205) (lf 1548473) (lf 1548473)) (node (lf 1786070) (lf 954852741669879836) (lf 1786070) (lf 1786070))) (node (node (lf 5704687645) (lf 1080992018976014504) (lf 111059801817096) (lf 5704687645)) (node (lf 16376070325) (lf 1121531563521933528) (lf 130855440597066) (lf 16376070325)) (node (lf 1646665) (lf 3408225) (lf 1646665) (lf 1646665)) (node (lf 14967038151) (lf 92369916117032) (lf 14967038151) (lf 14967038151))) (node (node (lf 14698373277) (lf 1144046262788374702) (lf 111060204470286) (lf 14698373277)) (node (lf 12416622761) (lf 139105000128700) (lf 12416622761) (lf 12416622761)) (node (lf 181424653697099) (lf 3416479) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711884953) (lf 837768497676632116) (lf 16711884953) (lf 16711884953)))) (node (node (node (lf 900812294652502148) (lf 17114587351) (lf 1144024267454660680) (lf 900812294652502148)) (node (lf 100066833784994) (lf 136905641074869) (lf 8781695092272004923406) (lf 100066833784994)) (node (lf 12819325103) (lf 3490079) (lf 12819325103) (lf 12819325103)) (node (lf 7583965263) (lf 900809545872900120) (lf 7583965263) (lf 7583965263))) (node (node (lf 149538950225934) (lf 1908841) (lf 1135043456478969976) (lf 149538950225934)) (node (lf 131404458745999) (lf 136356019486902) (lf 130857453863016) (lf 131404458745999)) (node (lf 178125984563269) (lf 3227975) (lf 178125984563269) (lf 178125984563269)) (node (lf 16443416773) (lf 900809546275553310) (lf 16443416773) (lf 16443416773))) (node (node (lf 14429905055) (lf 16846250187) (lf 7453232278088559411208) (lf 14429905055)) (node (lf 16577405111) (lf 2056315) (lf 9076707920249398837318) (lf 16577405111)) (node (lf 57729259970569) (lf 3228003) (lf 57729259970569) (lf 57729259970569)) (node (lf 5973401673) (lf 1116985077504344104) (lf 5973401673) (lf 5973401673))) (node (node (lf 14631256220) (lf 1657386792662138960) (lf 7231871352502177021966) (lf 14631256220)) (node (lf 16711622809) (lf 14093884496544902529086) (lf 16711622809) (lf 16711622809)) (node (lf 15705145547) (lf 3506559) (lf 15705145547) (lf 15705145547)) (node (lf 1827035) (lf 963869287243235380) (lf 1827035) (lf 1827035))))))
set_option maxRecDepth 524288 in
private def p11241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb542288011073e069429b42d38002060c0134171880e073429c82d305aa000407a80ff004e06940b883b502a9145e0078386880f054c0e6853905a6101c29c80fd07a60e3c22844cd87ae0f4c0a583d8871f0034009838e88cb087c17441cd81fa0b4c29c82d5039a054c1bb83b987720f4c265846388c6145c23244cb899a05740af84ca880f1144255815d095d0ee604a851508a107360d68171039a08b21bbc00104660dda1dbc3cf0026101a1dac53304590ece1d983b902960ed202ac05500a20eda29dc395012e0e5a29cc0ff01fa0b5407a8001003e00640d68537845a14d6032853384420182093c09501e2049a241c0d1012a07ac07d822d050202aa193c095064d10fe08f8482885f02bc13a4127824e038a1c9c0c901810d8e04a806306c6019a0e6c1cd02a9094604a800b001e00341fc83cd04a202b202bc05700aa0e4a14cc43f085e0a642014455846606940d3825282db05b4120853508a611540ac85328a6b025412080a30946057c299c41b04861062120c3dd07be09041e94525821a041a0cac19b02ea0652199c1090a49083e107819b06650c4e031806703e20c4a241c07d0216041a1bac063062703cc0384007800e000a04dc313013509260518248818f02ec063435383d607c40d943018906121c0c6848085e30afc185421384260b84180837505e10cce0ba8209066607ee1a981fa832f052c0cb439d873a000c0588396873b0e7400145138246144a298c21b045914be09180cd027913f6038806085bb13f41b584ed01ea08ec16e40e184b60382296c219045914a60f482cb0a5114ae12c825301a213ca294c2d503ee01940318527824a038a292c107024201f2291c21f05dd148611980f701f2096228fc3f907f6052c1ff451d8292143e0f2822c870301ec10e807e809b04640264345812a13a2100c2010301097e12f850e8593034414340a181420b22193c0f101c50c5e096830e858b007c00d80cf01550226044831707010a4625a8291096d0586162834502c105460c7832702a1146e17d82ea8a33072c27e451782b2116228ac4af01461282289c0cb0279141e11883050a0e127215ec0d3004d092e0b5801c830f061c11640e1860a0ba204fc0e1060a13b404f82bd0396092c07e82dc8a23086c13a450f84060602057c0cd018102b6057813b0159127612d850e86af04b4288414383d2050a0a0c15f02810cb624c849f031a127204ec0c902460274060431983aa06da0dfc1bf036903a610b835681bb0cb418c80dc809b03a40978088800b0014026451184460c2a287c30504e9143610b811b010d0b26164825889af007c00c84cf83ce06b4116448f891a123c0c88193099d123e26b818f09a51236248848d031a123a285c1270615142613a850784f61346066828a899b13440ad84cc8a0b00540384503857a0b040f482dc8a03056c09f44ff81f6018227ec3050575050e15b8142865f07a416d40e7822a039c19742b9843e049c15c830a89f707dc07f807089f308cc12a40d9840606d206bc0d9026e035a1f0c18302fd0d761f0826107b90d5e08d830284930d741ab824889ef08d4174807905d50db613f835506d909c60518098818f09c414880c68687063c1a144f187ea09a41f84343868605da1b8c0cd050d0d8e09180f301c5081e10381b68683063c0bb41fd84f2034c01c41bb82d20d8a0bcc1b90369053e17782e9028b043417d4005800a007a0a1c0f505b100261af8349001206140bc81f9045e0ce40a140098952139c1178341028a00241b841458012055c0a781c3036606dc0dd814503fa08b40d6802689cf074c255437189d608cc0a38149031206ec1b8822d03a206da0a1c1b50372050a1bbc1bf02910dce10381b486e307f41164369837e06ca13ec25b0651092613e824886cb032c0614363800e13c2097c31f025d05ee0fc817a844b0d3c112434b830a0d2a11bc23b046d0d8607180f300c504160c7837102ed040e081810502790d6e0ad814e82a3063c0a84359802e013218fc35b063d0d3e1b4834e86a70ddc1a9432b86ee0caa1abc37306c508be1b0822e844b0d64112433386ae0892097c333025d027e04a809e865b0cb4097433d811600da063c22f09ce0d92062c0c5026a031a188c31102f607e40db81c306790c9e193817a86770cec0a64351869e0da41a8437b840a060219bc323066d0de6045806684e30bf4138436f811600ea1aec35d045d0a86150823682df06bc069804c82db05b4115816e86cf044c17c431b834a08b2126c24d049e0072034c36f06b60c6c0344321847208da18bc31706410ca611e823686330dec1944315862a0c621a5c22f069605da1aac31506cd0d161b6836906890cee0a08335866a0cea19cc35506710c96045807c86270c94189814e83a7074c0aa437586f20dec1ba44f58216047409e44e5827604cc272432f865e04ba279c095015113c611d814889df0c8c1a344ed860a0b021b5c25b046d0cc613f812f06ce0da4198434186aa0d021a1c32702990c4e189834286930dac1a444eb8012000a1a5c4e706910c461a5822f06220d821b8c151064f0c9c1a3433586e20cd206dc0db013513a60028002867b08bc0a8835d064f0dcc19e40b3845e0c9c059435f86be08ba193c32709cf0dac1af432386e60c8a272c0950181068e0d1824504fd) (ReplayFast.packedGroup 6 0x29c145403982420e84012812d0196081c11a8221000208cc13c8317039608b40d68147040e0884090812d004a0e84065823504f20e741198317039608b40d6825303b60b8c0fe805b05ca0254024804700aa02b417d804f052600f402b8451007205b2090c235074200941038221000208cc177812101960d9411681ad035206bc0a38049008e040c00683a281970254065436586ca0004103823503ce0884119822b0a3a060401483a78456062a1d0c207038e0e821d2c0d3050d0e8e11a827b02a608cc04a8253012e02b40b643a1804a081c110829f808608b202ac13d020607f403f4025840e016c012829f0002015404a801b004a039c1cdc0ad06b7004422840e784661484295402586e600941ad811305f6081c012822106b6143c039805507360a74000801b012a0b7c0138455015a0e0c1e783cd01ce0f421adc35b00490a7e06b829f06e50156103822103ce08b40d2825480a7015402983b0873b0acc187439b80be081a1ccc22d03e201921cac0d7074e0eac1cc839f075a0e8c14b814b09a90b0e119809509e602b4068825280d30b0c076806885ab02540568001046605241dc42c788120f9c137840e83fb044c1ad40bd846a02f40fe405380aa014c1cc426d812a149a072c08f04590046008838705aa0e5202bc00d01ca0e541eb83df07ba09040cf81e3058e04ec099809504ce09b406183ca80ab015c02a83a4871f069c1c6c1af04a90e2e02380a88147116c25380a3097d0d9611a807500e60bba16bc1a5004d0ab615682d708610abe04a812906c905b60b684be855b0abc21a82ad08150e160928326839b073421c8245083507361218247083100f627c8001046600f40d681a9039a051c0af83d68707004422842e385c60b9403f4025800200921adc23500ea0d6a1b6c095019e005405442bd8002069c15e43398002025419c435b80e60bb2130c26108450ce607d801b015900d60d7803485b3069c01342c786da0b1a12ac001004d0456140822b046608d416c825506860ce201ac23506a600d413c40e7822a039a1a9c095046a032c13c4343819209e201fc315007d08960ca820904490ce61408233012a0954129816b01510cd604a80c9015205c4060402f805e0ef40188384805f00cc0178388849f003404a824e849b06bc0068001012a0cc4126826a849f093c1354331800206bc0d5801c8197032c06042c580020254162432b86a608b2189c09508f2028c2384311816e02ec2644307812a031406180cb006d0c0617f82e7812a0b9c23e42ff812a02dc05d84c285cf02e424842ab87ea0aac1f940b1882602c41f942db880a0aac20042af85560abc20742d788820ac420642d3835e09d210bc095042d099613182650875025e04b84f104de09b421e42d1850212720afc09502bd0b3e294822c859704ac08f82ea842f04740714089842e022417f40c78326031a15ac2b50a15027e04f836a80a7014402983fc850b003429a8503059608b2135c0d1015509a611a85090509057e128846302be056c25d425188a612e405184a281ff07dc07f82da84730c4c0d9420f835a00da07ac1ff01e9040627d82be814308e405040e781ce0cac0804009851a00220e7c131027203020dbc35b066a14020ccc18f0621065e0c28342827f0ce41f0813e82e3011401b410981a203c409e40f9833a03e207ec12b061503e6108819681eb073c0db40dd8212047c09e40b385620fba008c38f00220e0a04bc3ed084e09ac215404f80020e72006c00d0769004e1bf831f0a19003606e80f901fe013c006839904a2004c1c581ad07f1013e07f80fd08a200660008019035a007a006c19901ba05c407e80f501fe0394107800d04ce025c05a826903560b4411f82cf009e12d4259828d0165013e08a8331009e0ea2168c2d301b909a600680fd01ba025428a82330502095a04bc00d01ba02540f08514801b037404a800d0a2900e6009838f07d206bc1368418801b03fc07e80dd027604cc04a80c301ea083c04b823505a2055c0d681a502c600e40bf800d091e0732006c095001a0e8c134839685a308cc04a823504ae054c0d781a7071e00e40bf83a3072e0e0c134c0310601083e1cd83b7001a06b41c640978a76025c009800d07d206b41c441e1846a0a0413c41d9846a0a0413a40dd82e2000404a80fd01ea03fc09d813301ba07641d082d707ae0ed41148065080e135c061830f07960f8c137846883b30b4407e800101fe04dc09981e1041e007c0d6822d03b20c1c10d8223020e02020ecc2d103c203fc00080fd041e007c0d6822d01ea0764160420f81ba11420f0c0fd01ba000407f801908a1037607e80ff072a03d41e780e5026e04ec09983b507ae145c15482cf099606b40d281ab07aa09a415983d903c2083c1e8811501b9083e08382e705be083c1ed426987ba0e1c1eb8095046a0f8c13a826901860f2c01c80310921132e1ca80010466054c1e9800f070e06a40a384ca8a2f03f407f8395076a0e8407a81710466025409d813305ae101c061853304ae0f4c0d785168a670f5c11a81ad034a058c01c817f091d101e11a828104f213940458060876b03fc07a8065074203fc07a83b4874303fc07a81e900c90b5600783d285a7025428a41cd882e06b41c8401180220e7a0b8c0fd01fe05c41ca81cd07060b4c1d080f50a72)) (q (ReplayFast.packedGroup 6 0x9ec29781fc807b0004119851d038600f426b80f7058900f604a80ad007a00ec05a84d1014e054c04a84bb08b2129425c815b077e105c1cf809b042a013201ec095015a05bc05384788043079c00081eb03d2025401b801b01ce02b40088021005a110a010c4e501a9004e000803d002602a401e8021005600941038235045a0b8c01f8041074a00b201fc095015d004e01e80210056004c0178025040e08cc04a8235034e14b41168181043e0154171818b04d200fc0b780af005900fe0dd8169053a096201ec021005601740098025040e025411a82df007a08b410f82e5018a0f2c1de83ed07e200b404b83f5033e03a41be8355034609fc1f4823f048600e41f98017001a0cbc15b8284807b00840158001046a08a401e827506120d4c16b8095045200f424e80210056009402b84e5046a09d418480e300260522010c025040e008401f803d043e0b8c05e803b023e0c1a05ec095018a025c23d403d80ba004c01280010466025411680bd034a06a400e8257006e00f406283ca817b02f405fc043006d02f604a80c5059500fe01f838f045900fe010805d004a081c114820d043e0dc414383bd07da0fd4069811b007e0e22010c025040e025411a80bd017e069c11682e3062e010408f8021019a00dc06040bf817a060c009802f004a081c0e18233046a0b9424e8275045a0c240d281a902a6062412b8037017e0ddc053844d093206dc24a40bd804a081c11a80c3006e02f4172829e817f003419740bd804a030c01d80bf006e02f4133820705be06bc139822d041a08640a1813d001a0462061c207012a08d4061822d05c60b9402080af823e02ba061c23500020e3413a82790612032c01340a9835e009a02ec207000208d405a805d008209e41168087835e0b6202ec025016a0bba02bc23504f206bc0164041843e09ea009c041016a004c180404184be009402b83bd0026081c16f805d0452083410f83ed07ea046c16483f1012e067c181837d062a0d5413f823f04c60254056800b00820e24010831680bb015c0098025045a01740d481af0595017601d8255034a0fb401681530919015e0098025012a031406480a90186047c17181710459004e02b8267004a081c11a82df04f609d4064824f00ba08b4106821905c6050c18b819b023e04f40158037010e0084009405d846a09d413d8095032a0764272826a80af0094103821f06120c14093822d00ae13fc19a4057840e087c1168095046a09e40f081ab035e0ce4135402f81f600bc02e82fb005e015c07d402f805e06840128305024e13fc10381a1060a00bc093821f004a07f408a407180e20a6414a8400822b08d41168175022903ee01781a1004a03ec0908305024e0182090c025005e03ec09081a1040e0094017814501f60c5c0e081e900c2146410b41c1846a08b40ca827b033702540cd419585a600da07dc145005e06840128207012a08d40f580fb032a141401b8317090609dc0cdc11f0725065601781a1004a081c10f8309060a06541164145840e066c0a281eb046a0bac012802f03820184193813105f5070610381e90a3206820a2c2e3005e06840128095045a0c3c0988139026e051416880aa83370094171802f0342081c1848305064e09040cac235028a05d61418342828b0c9c27f8115812a04540554119810e004e1e08425002603a2017c145005d021e0ba8119010e0c7418f834f06fe0c0c2158195086d05d61e183c7041206540ba81fb0699046608d81190856110421b840f0336089407981e3075d00be103802f03ce06840128095046a08b40d2820f035609e40e782fb04ca0984210407185360a62017c025040e00bc038813903820bec12342e5843e09d20e0c071027604d401781a1004a08ac0a4c18909f901c60d0820705ca07ac0a48131026e050c11680710313000400e8331008a0d4a0a4c149027a0684184823506260c3a0a4c2e5040e07ac0a980010466003403581d1045a05240e08189028d05260008233029209641dc4317804a081c10c807c8627047c13d42e5805e0b920a1c055021a0b8a02ec11300ad00be1038143000208cc02e801f06e607940e0814703a208b40d481a7005d0c3e11a851a85cb009403042cb87e2098e13183ea8153025406480a90266030a0d0c025046a0b94183813105f60b2a01fc1a1010e00fc18e4301804a0bbe01d830085db054c0ed42e98172125a172c2e5004a00ec23942e584be009401d8207005a076c0a984cf028b01540a282e3840e08d410c8522848f0154120c22d03fb07ac03041db891e0c041f641cd817600e41eb8033077505b604a80b9090104860788060820702dc22640a7839a0902051c3e907e6091c1e54077812a121405c849e807b025401b80c5007200f4189844280af08d4174807705d50156103823504321192024c13b00e100be119809504a60e6a016c02f07860e4401683ec807b00bc05d83ec807302540514025807200941038221000200f411681a900ea00a201ec039000201d4014820703ca000411981e70292097c1d34039804a081c110803909ee04b401e822d006a075418b403d804a0e8401c84f7025a032c103822100b608d417680010456072c187827902de034c26b803d020500e6012812105c600841d08121004a04b4103805b0442000401c81af02de034c26b8055007b) (ReplayFast.packedGroup 6 0x5fc05e400b80b6023402c808b000a025400582c1003e03040158025055a03fc126816b012e00b4248815509a602dc066402d812a130a012c005000213640438096803f0b040028095046a0af413a80c5012e007c07f82ad09b1007e002804b00020294125400b800a08a40098001012a08d4178830d049a00d413c80c101920b5c0c4400580160094016800500ce01b40724005800a007c073802502aa00b4005806d045a049c05e401f801603cc016806d00b208b410d808100fa007c27a402d804a002c01681f1045a023c05a402d804a06ca015c013012a08d4047808d014d009600581eb045a049c00282190442004c040843f046a087c13d82ed001607ac11682190442004c040843f003e0014012835900590096002800b03d608b40eb8235043e08641108013010210fc13d8127008100160058013000a07ac1168221043200ec21f8080800b002c00281f5045a024c0618017016900160058005007a014400681f7045a08341c080930186020401d836d04360d8c01d802b05520b0407d851304ce043c027805300be00941df841f08220b8401f4051807a002c02882bf01e6022c1b7833d00f6020c289405180a20184048803a80c30144091837880a3002c1bc80f304da045201ec03d0016004c045836f06c610fc15d821b065500f600f81210056002c0fb822d041a00f4049824f0076047c183827301ba099c1bc82170552014c02f802507f20efc20f805107a5017e21583c307f601441eb4053878a10d41ff83d900a3021408d80eb025d013e214841d086600960ef80f8803f004c08b400b803e002c012822d03d207bc031801300e601e41998052804b007c005800d01ea009201ec013046a024c01d811f087e14441834025842e14d200fc03d004a0204005800d0002023c11681f303d2006c162801f059a046201ec02501020394012800b03d207cc0a981ef01020034032826d059a0b52012c00b004a087411681ef00790096005806304320092020c47b05ce11dc23a818d07d900f60da81ff004a06ca005c0610082017c0d98041011e08b40f6800b037a035a005c0610082022c09280010016032c04e801b06b5002e030804100be004c092808f007a0aec186808b000208d413c800b003e013c0b7838280170184020805f02aa001411982a5072a00f406f82a9011e08b40ee8125012a026c084826b001608fc0418069095601441d940698a3e0fec20083f901da06740b0403d8082023c116806100be022c0028013000208cc11a8357070a09b4010813b024203bc13d803d03da096400f804f0512025c01c4061808200140098235011e022c032822d03ca072c0e483570042018403a81810179018611982a301ae014a020c01300c201f4040810b00810186031821900dd013e0aa84cd09550106083811d00c100160098131026a00141b3807e800b04c4078808b0252044409c8013046a04c400280e3061a028c116830b01e20aa40ee81350466025406081cb04f20afc02c82f505160a4c153823f0082096404d800b009e01a405840f1826a01ec009836681c7088c10d8132800b001407b822100df071c11640058366001407b8137011e0e62002c0f70262028c00080e301e203cc089808f0116008411681ed003e0014008806e826f088428740e3812a038c02f82ba8227004c119813701de0a9c17b40f7826204d405180130466025403d811305ee050c116813d0a1e0a9c0a280ef01ed05160fe813c828704c409980a3043204f615d811500cd04d600985248267004c03e80810226041a098c01302620be2094c01305f1028e00980a305f1049e11a8200821b03ec03040c3812600da051c0c3012a044c086807b00fe0874167409b81e20b0a037c23304b2119c04a809b01450016115813b00de001208bc1350272041a01ec117024e00f414c82970859049e15d8233054e136c09382ab07dd049e04a84c5016e124a08bc3ff07ee0ff41f282db080a100c01e81170416084a007c3e9072e003c1c44121802604cc09b810682330e14032806f06d903e6108814b01f20d440e24115812a0d8207dc03b02460c1a07bc1cb01c50346068826f0199008604a8235018a008421740e980c60ae403040e7812a08d406281cf09ca14bc13a40d5812e00b422740d38466094c000809500360e6a068c4350296107a066c3ed07de052c1f440c380260bd205ec23504f6076a05ac37500cd02be22580b708bd02ae04a80ac8153059c0a340a78616030413d409b888a02dc22e409982a605540eb831a81130da40df81c300e307e40a8405d80260daa02bc231029d015611e823b0466141c11582dc809b0134174847e809b02dc05d84c6808307b4298403f8236022201ec1b900e100be05b818f013213bc0bb402583d208b2010c12902460182009c02f040e004c0f4823303ca0a8c17982a7044e079c000822b0a3a07ac012823502a6008401e802b007e010412c84d702de013413c81cc809b08cc12c83e902be0f2a020c03f040e0094009802f03d208cc0f282a705460bcc01081e70456025411a80f7019e02ac09e825305920c2413d403f840e004c012802f03d208cc0f282a705460bcc010803d0056139428981fc807b081c0128013005e089c0f4823303ca0a9c15182f30042079c11581eb046a00f412982590a420344164813d0612))) (q (q (ReplayFast.packedGroup 5 0xcf40078281015a004400a8013002e00641e9838707ae00c42248159088d0066002800d035e002c00081ab00360cf411a81a702fe02540078281015a004400a8013015e08cc0a3815304a2118c0c28414802f00540098005001a06bc00581ab012a000400d800f050202b4008833d0206118200ac00f000a00340d7833d001609cc0104013800a00340d7800b03560254000801b001e0a040568011046a069c0bf8233028e0f2c1f58251030a115a007c005001a06bc19e8235034e05fc0d5802a801b005c00a8019012e003c00680050352004c00080950052011c1b380ad00720d7200cc00f002e002c04a80c5055e0432006c005035a08cc04a825704a6033c006838a801f005c04a833d018a005404b800b000a000400c800f003a02ac16b801a803b000400e801b08d10076002823502ae06940b1816502d605fc236846b089e065c2374015800a08a4009830d025a0052007c095002e0cf406280970922005c19e800b05fe0254062800500020b5c007401980160014000801905ae004200cc00b000a006400b8095067a031400e808d002a035200ec095018a00141148013061a025c2344017800a000411a827504f204ac00a8017006a009a00bc013000a08a411a8275001606940d4801700ca0ad40694017800a06a400581a5046a09e413a8013045203f415980d2802b002c00980e8801700140008235001600940358015034a069c0d4801d002e09d413c812b0669005e0028015045608a40c38005002a06a40058037012a0314115809903b500560128005000208cc054800b004a00b400a801704a9005611a817f000a06c40228015003e09d413c812b0311007e1198257012a00f4026801f084e105c1eb8245062201da00fc03d0466095c0a9803b007e0f4c1dd81590066007a01fc095018a054c01f83bf0066010201fc159048a007c01983c8807b0254062823304ae054c1f683f107d20f2c122803b865a00ec271818f09c100ee0c9819109b900b61c68004804b00941c780048057054c04a80c503b50096002802b045608a40c38024805708d40bf8025804a025401580c503a6076a015c00500860cf2012c025000a08a4009823504ea09e409581d5061500960058005045602d200fc16d0935002e002822b00160124005805b00b20404046808b012a030402d815500b2001400983570056007c0128489090e122c24082fd012e10ac0d580d0804b022c02c805b012a0234060801306ae00ac00f80250059007e00f8025098202dc1fa80b307cd00960aa8005046a025c16380bb0356069c1fa83ed07de03340bf81910562137a00fc155000a08d42488097034e) (ReplayFast.packedGroup 4 0x12b400684a1095202dc0c2800f020a0d1c0e1832301b613b2009c05d04b6080c06c802b002a0382005c00100520034250818f0952002c00d8197030a008c0ab80a1005d00360e984ab001a097c256825b0016004c0cc80250969002e254800b095d003614884a906be0d240078005095a114412e800c80370d2c2544001804e12b4000847309ce00741a28450800311cc2738027095a12a4001802d0952006c2598009000212d2016c08900460662013c4e7004e000a015c30500ad00760c7801c8023000c25e82670006139a006c15b0019000e25880050022000c0c6801d08a1000e2568003040a097c18c84b708e6031c25a4003840a000a008c0110951000e001817c800f001c014c4ad004f09741bd400d827e08ba003c4ad094212ac25784b1040a001c25480b9001a0014228400d82f20032003c25f000e06fc228802302ba0922012c28d0965008e259828f096d008602a805c803f096c00c40038006008c192401d82b60072000c01b000100760a6833b067e06e41a4817b03690006000809e8037000413e40078002001a00cc001046d005e0008328802b0004150401380020c82008c00109d5003e0c28340801b050419b8270801705640cb4005800213a2001c003000300140008233012a002c00681ab035e069c0a981470036)) (q (ReplayFast.packedGroup 2 0x7440e380bf0459000623981d30956000c003825d02e6002c0e98001001d001e001800b03a60004004800d0042007c12d805d002e070c003807100550036005802d0959002600181d3001a007c00384b500120224259400d801a12b2007c019000d003614881988017074c00881d309560004006800b0026) (ReplayFast.packedGroup 0 0x4002808b0472))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11241 : (runProg 5 (evenMask 217) (s11241,get4 s11241 0) p11241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h9 h21 h22 h25 h50 h51 h54 h67 h74 h75 h82 h85 h89 h103 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u54 (R u22 (R u21 Z1099 21) 22) 54)
  have u18 := (R u54 (R u22 (R u21 Z1102 21) 22) 54)
  have u30 := (R u54 (R u22 (R u21 Z1104 21) 22) 54)
  have u6 := (R u54 (R u22 (R u21 Z1105 21) 22) 54)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u16 := (R (R (R (R Z6357 u18 18) u25 25) u82 82) u89 89)
  have u80 := (R (R (R (R Z6358 u18 18) u25 25) u82 82) u89 89)
  have u64 := (R (R (R (R Z6359 u18 18) u25 25) u82 82) u89 89)
  have u128 := (R (R (R (R Z6360 u18 18) u25 25) u82 82) u89 89)
  have u70 := (R (R (R (R (R Z6948 u6 6) u18 18) u25 25) u82 82) u89 89)
  have u10 := (R (R (R (R (R Z7204 u18 18) u25 25) u74 74) u82 82) u89 89)
  have u13 := (R u10 (R u9 (R u1 Z411 1) 9) 10)
  have u41 := (R u10 (R u9 (R u1 Z415 1) 9) 10)
  have u77 := (R (R (R (R (R Z7400 u13 13) u18 18) u25 25) u82 82) u89 89)
  have u105 := (R (R (R (R (R Z7515 u18 18) u25 25) u41 41) u82 82) u89 89)
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s11241 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u77 Z2336 77),Z4458,(R u65 Z22 65)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z2872,Z7098,(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1489 u13 13) u25 25) u30 30),(R Z3234 u64 64),(R (R (R Z1489 u13 13) u25 25) u30 30),(R (R (R Z1489 u13 13) u25 25) u30 30)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),Z3886,(R (R (R Z1923 u69 69) u97 97) u103 103),(R (R (R Z1923 u69 69) u97 97) u103 103)⟩⟩,⟨⟨(R u70 Z288 70),(R u112 Z2434 112),Z4606,(R u70 Z288 70)⟩,⟨Z989,Z2989,(R (R (R (R Z7490 u18 18) u25 25) u82 82) u89 89),Z989⟩,⟨(R u96 Z1601 96),Z3467,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2039 48),Z4086,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),Z2645,Z4726,(R (R (R Z379 u6 6) u16 16) u24 24)⟩,⟨(R Z1195 u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z7562 u18 18) u82 82),(R Z1195 u85 85)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3649,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2188 u74 74) u110 110),Z4218,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u54 (R u22 Z2749 22) 54),Z6812,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u75 Z1406 75),Z3109,Z7783,(R u75 Z1406 75)⟩,⟨Z1843,Z3773,Z1843,Z1843⟩,⟨(R u48 Z2249 48),Z4306,(R u48 Z2249 48),(R u48 Z2249 48)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u48 Z2350 48),(R Z4482 u103 103),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z749 u11 11) u16 16),(R Z2891 u128 128),Z7105,(R (R Z749 u11 11) u16 16)⟩,⟨(R u96 Z1546 96),Z3252,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u70 Z1963 70),Z3994,(R u70 Z1963 70),(R u70 Z1963 70)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u86 86),(R u112 Z2474 112),(R Z4642 u103 103),(R (R u70 (R Z298 u69 69) 70) u86 86)⟩,⟨(R Z1036 u82 82),Z2999,(R (R (R (R Z7512 u18 18) u25 25) u82 82) u89 89),(R Z1036 u82 82)⟩,⟨(R u96 Z1606 96),Z3572,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2071 112),Z4106,(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z2651 u50 50) u51 51),Z6739,(R u70 Z395 70)⟩,⟨(R u96 Z1232 96),Z3080,Z7619,(R u96 Z1232 96)⟩,⟨(R Z1762 u97 97),Z3665,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u75 Z2224 75),Z4238,(R u75 Z2224 75),(R u75 Z2224 75)⟩⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z2795,(R (R Z6835 u25 25) u89 89),(R (R Z590 u11 11) u16 16)⟩,⟨(R u32 Z1419 32),(R Z3152 u121 121),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z1860,Z3830,Z1860,Z1860⟩,⟨(R u112 Z2274 112),Z4382,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩⟩,⟨⟨⟨Z160,(R u48 Z2406 48),Z4514,Z160⟩,⟨(R u77 Z764 77),(R u49 Z2904 49),(R (R Z7124 u25 25) u89 89),(R u77 Z764 77)⟩,⟨(R u96 Z1558 96),Z3326,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z1993,(R Z4018 u103 103),Z1993,Z1993⟩⟩,⟨⟨Z310,(R u113 Z2507 113),Z4682,Z310⟩,⟨(R u22 (R u21 Z1044 21) 22),Z3018,(R (R (R (R Z7518 u18 18) u25 25) u82 82) u89 89),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u96 Z1643 96),Z3617,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2079 u103 103),Z4138,(R Z2079 u103 103),(R Z2079 u103 103)⟩⟩,⟨⟨(R u10 Z471 10),Z2674,(R (R (R (R Z6795 u18 18) u25 25) u82 82) u89 89),(R u10 Z471 10)⟩,⟨(R u96 Z1245 96),Z3088,(R (R Z7699 u25 25) u89 89),(R u96 Z1245 96)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3721,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z4270,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z2813 u51 51) u53 53),(R (R Z7082 u18 18) u82 82),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1444 96),(R (R Z3181 u30 30) u64 64),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z1869,Z3866,Z1869,Z1869⟩,⟨(R u112 Z2281 112),Z4406,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u112 Z2428 112),Z4574,(R Z188 u67 67)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2962,Z7139,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1578 32),Z3395,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2030,Z4070,Z2030,Z2030⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R u113 Z2550 113),Z4710,(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R u21 Z1161 21),Z3044,(R (R Z7525 u18 18) u82 82),(R u21 Z1161 21)⟩,⟨(R u96 Z1649 96),Z3639,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2136,Z4166,Z2136,Z2136⟩⟩,⟨⟨(R u75 Z544 75),(R Z2678 u115 115),(R (R Z6800 u18 18) u82 82),(R u75 Z544 75)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z3101 u128 128),(R (R Z7728 u25 25) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z1821,Z3761,Z1821,Z1821⟩,⟨(R u75 Z2234 75),Z4290,(R u75 Z2234 75),(R u75 Z2234 75)⟩⟩,⟨⟨(R u77 Z660 77),(R (R Z2836 u103 103) u115 115),(R (R Z7089 u18 18) u82 82),(R u77 Z660 77)⟩,⟨(R u96 Z1452 96),(R (R (R Z3208 u110 110) u118 118) u128 128),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z3880,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2295,Z4430,Z2295,Z2295⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u105 Z2338 105),Z4462,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R u77 (R u70 Z705 70) 77),Z2876,Z7099,(R u77 (R u70 Z705 70) 77)⟩,⟨(R u77 Z1502 77),(R Z3235 u64 64),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z1924,Z3974,Z1924,Z1924⟩⟩,⟨⟨(R u70 Z291 70),(R u112 Z2437 112),Z4614,(R u70 Z291 70)⟩,⟨Z999,(R Z2993 u121 121),(R (R Z7491 u18 18) u82 82),Z999⟩,⟨(R u96 Z1603 96),Z3500,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2047 48),(R Z4090 u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩⟩,⟨⟨(R u70 Z383 70),Z2646,(R (R Z6734 u18 18) u82 82),(R u70 Z383 70)⟩,⟨(R Z1196 u85 85),(R Z3073 u64 64),(R (R Z7584 u25 25) u89 89),(R Z1196 u85 85)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3651,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2189,(R Z4222 u103 103),Z2189,Z2189⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u54 (R u22 Z2750 22) 54),(R (R Z6829 u25 25) u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1408 u89 89),Z3134,Z7804,(R Z1408 u89 89)⟩,⟨Z1850,Z3794,Z1850,Z1850⟩,⟨(R u48 Z2261 48),Z4310,(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩⟩,⟨⟨⟨Z141,(R u48 Z2360 48),Z4490,Z141⟩,⟨(R u77 (R u75 Z761 75) 77),(R (R Z2892 u118 118) u128 128),Z7106,(R u77 (R u75 Z761 75) 77)⟩,⟨(R u96 Z1548 96),(R Z3260 u128 128),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z3998,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩⟩,⟨⟨Z300,(R u112 Z2481 112),(R Z4646 u103 103),Z300⟩,⟨(R Z1037 u82 82),Z3005,(R (R (R (R Z7513 u18 18) u25 25) u82 82) u89 89),(R Z1037 u82 82)⟩,⟨(R u96 Z1607 96),Z3591,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2073 112),Z4110,(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨Z398,Z2669,Z6740,Z398⟩,⟨(R u96 Z1235 96),Z3081,(R (R Z7688 u25 25) u89 89),(R u96 Z1235 96)⟩,⟨Z1770,Z3668,Z1770,Z1770⟩,⟨(R u75 Z2225 75),Z4258,(R u75 Z2225 75),(R u75 Z2225 75)⟩⟩,⟨⟨(R u75 Z599 75),Z2796,Z6844,(R u75 Z599 75)⟩,⟨(R u32 Z1424 32),(R Z3153 u121 121),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z1863,Z3854,Z1863,Z1863⟩,⟨(R u112 Z2275 112),Z4386,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩⟩,⟨⟨⟨Z161,(R u48 Z2407 48),Z4542,Z161⟩,⟨(R u77 Z765 77),Z2946,(R (R Z7125 u25 25) u89 89),(R u77 Z765 77)⟩,⟨(R u96 Z1561 96),Z3328,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z1996,Z4050,Z1996,Z1996⟩⟩,⟨⟨Z320,(R u113 Z2510 113),Z4686,Z320⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z3031,(R (R (R (R Z7519 u18 18) u25 25) u82 82) u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1644 96),Z3618,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z4150,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩⟩,⟨⟨(R u10 Z472 10),(R Z2675 u115 115),(R (R Z6796 u18 18) u82 82),(R u10 Z472 10)⟩,⟨(R u96 Z1247 96),Z3093,(R (R Z7701 u25 25) u89 89),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3735,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z4274,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩⟩,⟨⟨(R u77 Z647 77),Z2822,(R (R (R (R Z7084 u18 18) u25 25) u82 82) u89 89),(R u77 Z647 77)⟩,⟨(R u96 Z1445 96),Z3191,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1871,Z3868,Z1871,Z1871⟩,⟨(R u112 Z2285 112),Z4410,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u112 Z2430 112),Z4578,(R Z189 u67 67)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2965,Z7141,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1582 32),Z3437,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2032 48),Z4074,(R u48 Z2032 48),(R u48 Z2032 48)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R u113 Z2551 113),Z4714,(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R u21 Z1164 21),(R (R Z3046 u115 115) u121 121),(R (R Z7533 u18 18) u82 82),(R u21 Z1164 21)⟩,⟨(R u96 Z1652 96),Z3642,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u105 Z2164 105),Z4190,(R u105 Z2164 105),(R u105 Z2164 105)⟩⟩,⟨⟨(R u75 Z545 75),(R u113 Z2718 113),(R (R Z6802 u18 18) u82 82),(R u75 Z545 75)⟩,⟨Z1360,(R Z3103 u128 128),(R (R Z7730 u25 25) u89 89),Z1360⟩,⟨Z1822,Z3763,Z1822,Z1822⟩,⟨(R u75 Z2235 75),Z4294,(R u75 Z2235 75),(R u75 Z2235 75)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z2839 u103 103) u115 115),(R (R Z7091 u18 18) u82 82),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1456 96),(R (R (R Z3210 u110 110) u118 118) u128 128),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3881,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2319 u13 13),(R Z4438 u103 103),(R Z2319 u13 13),(R Z2319 u13 13)⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u105 (R u77 Z2339 77) 105),Z4466,(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z746 u11 11) u13 13) u16 16),(R (R Z2887 u118 118) u128 128),Z7101,(R (R (R Z746 u11 11) u13 13) u16 16)⟩,⟨(R u77 Z1508 77),Z3248,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u54 Z1930 54),Z3982,(R u54 Z1930 54),(R u54 Z1930 54)⟩⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u86 86),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4618,(R (R u70 (R Z294 u69 69) 70) u86 86)⟩,⟨Z1034,(R Z2994 u121 121),(R (R Z7495 u18 18) u82 82),Z1034⟩,⟨(R u96 Z1604 96),Z3506,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2067 112),Z4094,(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z386,Z2647,(R (R Z6737 u25 25) u89 89),Z386⟩,⟨(R Z1197 u85 85),(R Z3077 u64 64),(R (R Z7585 u25 25) u89 89),(R Z1197 u85 85)⟩,⟨Z1749,Z3656,Z1749,Z1749⟩,⟨(R Z2214 u11 11),Z4230,(R Z2214 u11 11),(R Z2214 u11 11)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u54 (R u22 Z2754 22) 54),(R (R Z6830 u25 25) u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1413,Z3135,Z1413,Z1413⟩,⟨Z1856,Z3821,Z1856,Z1856⟩,⟨(R u112 Z2269 112),Z4370,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩⟩,⟨⟨⟨Z158,Z2401,Z4502,Z158⟩,⟨(R u77 (R u75 Z762 75) 77),(R u49 Z2895 49),(R (R Z7119 u25 25) u89 89),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u96 Z1549 96),(R Z3261 u128 128),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z1989,Z4002,Z1989,Z1989⟩⟩,⟨⟨Z308,(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z4662,Z308⟩,⟨(R Z1038 u82 82),Z3006,(R (R (R (R Z7514 u18 18) u25 25) u82 82) u89 89),(R Z1038 u82 82)⟩,⟨(R u96 Z1608 96),Z3614,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2074 112),Z4114,(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R Z404 u80 80),Z2671,Z6742,(R Z404 u80 80)⟩,⟨(R u96 Z1236 96),Z3086,(R (R Z7691 u25 25) u89 89),(R u96 Z1236 96)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3682,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u105 Z2226 105),Z4262,(R u105 Z2226 105),(R u105 Z2226 105)⟩⟩,⟨⟨(R u75 Z600 75),Z2797,Z6852,(R u75 Z600 75)⟩,⟨(R u32 Z1432 32),(R Z3156 u121 121),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1867,Z3862,Z1867,Z1867⟩,⟨(R u112 Z2279 112),(R Z4390 u103 103),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩⟩,⟨⟨⟨Z184,(R u48 Z2410 48),Z4554,Z184⟩,⟨(R u113 (R u65 Z872 65) 113),Z2958,Z7131,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1573 32),Z3335,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2001,Z4058,Z2001,Z2001⟩⟩,⟨⟨Z334,(R u113 Z2517 113),Z4690,Z334⟩,⟨Z1148,Z3032,(R (R (R (R Z7520 u18 18) u25 25) u82 82) u89 89),Z1148⟩,⟨(R u96 Z1645 96),Z3632,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z4158 u103 103),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩⟩,⟨⟨(R u10 Z475 10),(R Z2676 u115 115),(R (R Z6797 u18 18) u82 82),(R u10 Z475 10)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z3094,(R (R Z7702 u25 25) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3756,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z4278,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z2834 u103 103) u115 115),(R (R Z7086 u18 18) u82 82),(R u77 Z648 77)⟩,⟨(R u96 Z1446 96),(R (R (R Z3205 u110 110) u118 118) u128 128),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1873,Z3873,Z1873,Z1873⟩,⟨(R u112 Z2286 112),Z4418,(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u112 Z2431 112),Z4582,(R Z190 u67 67)⟩,⟨Z967,Z2984,Z7146,Z967⟩,⟨(R u96 Z1599 96),Z3464,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2035 48),Z4078,(R u48 Z2035 48),(R u48 Z2035 48)⟩⟩,⟨⟨Z353,(R u113 Z2556 113),Z4718,Z353⟩,⟨Z1184,(R (R Z3047 u115 115) u121 121),(R (R Z7535 u18 18) u82 82),Z1184⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3644,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u105 Z2165 105),Z4198,(R u105 Z2165 105),(R u105 Z2165 105)⟩⟩,⟨⟨(R u75 Z548 75),(R u113 Z2719 113),(R (R Z6807 u25 25) u89 89),(R u75 Z548 75)⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z3104 u128 128),Z7770,(R (R Z1383 u11 11) u25 25)⟩,⟨Z1828,Z3767,Z1828,Z1828⟩,⟨Z2242,Z4298,Z2242,Z2242⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u54 Z2841 54),(R (R Z7096 u25 25) u89 89),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1457 96),Z3222,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z3884,(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,⟨(R u105 Z2333 105),Z4442,(R u105 Z2333 105),(R u105 Z2333 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u105 (R u77 Z2340 77) 105),Z4474,(R u65 Z65 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z2890 u118 118) u128 128),Z7103,(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3249,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u70 Z1954 70),Z3986,(R u70 Z1954 70),(R u70 Z1954 70)⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u86 86),(R u112 Z2473 112),(R Z4634 u103 103),(R (R u70 (R Z296 u69 69) 70) u86 86)⟩,⟨Z1035,(R Z2996 u121 121),(R (R Z7497 u18 18) u82 82),Z1035⟩,⟨(R u96 Z1605 96),Z3521,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2070 112),Z4098,(R u112 Z2070 112),(R u112 Z2070 112)⟩⟩,⟨⟨(R u70 Z392 70),Z2648,Z6738,(R u70 Z392 70)⟩,⟨(R Z1200 u85 85),(R Z3078 u64 64),Z7593,(R Z1200 u85 85)⟩,⟨(R Z1761 u97 97),Z3663,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z4234,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z2787,(R (R Z6833 u25 25) u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1414 32),Z3147,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z1857,Z3829,Z1857,Z1857⟩,⟨(R u112 Z2273 112),Z4374,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩⟩,⟨⟨⟨Z159,(R u48 Z2403 48),Z4510,Z159⟩,⟨(R u77 (R u75 Z763 75) 77),(R u49 Z2898 49),(R (R Z7120 u25 25) u89 89),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u96 Z1557 96),(R Z3262 u128 128),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z1990,Z4010,Z1990,Z1990⟩⟩,⟨⟨Z309,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z4666,Z309⟩,⟨(R Z1039 u82 82),Z3009,(R (R (R (R Z7516 u18 18) u25 25) u82 82) u89 89),(R Z1039 u82 82)⟩,⟨(R (R u32 (R (R (R Z1642 u16 16) u24 24) u30 30) 32) u64 64),Z3615,(R (R u32 (R (R (R Z1642 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1642 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R u112 Z2076 112),Z4118,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R u10 (R u9 Z462 9) 10),Z2672,Z6744,(R u10 (R u9 Z462 9) 10)⟩,⟨(R u96 Z1244 96),Z3087,(R (R Z7697 u25 25) u89 89),(R u96 Z1244 96)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3684,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u105 Z2227 105),Z4266,(R u105 Z2227 105),(R u105 Z2227 105)⟩⟩,⟨⟨(R u75 Z601 75),Z2807,Z6859,(R u75 Z601 75)⟩,⟨(R u96 Z1440 96),(R Z3157 u121 121),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1868,Z3863,Z1868,Z1868⟩,⟨(R u112 Z2280 112),Z4398,(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩⟩,⟨⟨⟨Z185,(R u48 Z2411 48),(R Z4558 u103 103),Z185⟩,⟨Z941,Z2959,Z7133,Z941⟩,⟨(R u32 Z1574 32),Z3339,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2002,Z4066,Z2002,Z2002⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z4706,(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨(R u21 Z1160 21),Z3035,(R (R (R (R Z7521 u18 18) u25 25) u82 82) u89 89),(R u21 Z1160 21)⟩,⟨(R u96 Z1648 96),Z3633,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z4162,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩⟩,⟨⟨(R u10 Z478 10),(R Z2677 u115 115),(R (R Z6798 u18 18) u82 82),(R u10 Z478 10)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z3099 u128 128),(R (R Z7708 u25 25) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z1818,Z3759,Z1818,Z1818⟩,⟨(R u75 Z2233 75),(R Z4282 u103 103),(R u75 Z2233 75),(R u75 Z2233 75)⟩⟩,⟨⟨(R u77 Z654 77),(R Z2835 u115 115),(R (R Z7087 u18 18) u82 82),(R u77 Z654 77)⟩,⟨(R u96 Z1450 96),(R (R Z3206 u118 118) u128 128),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z3875,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2287 112),Z4426,(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),(R u112 Z2433 112),Z4586,(R Z191 u67 67)⟩,⟨(R (R Z986 u67 67) u115 115),Z2988,Z7159,(R (R Z986 u67 67) u115 115)⟩,⟨(R u96 Z1600 96),Z3465,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2038 48),Z4082,(R u48 Z2038 48),(R u48 Z2038 48)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),Z2628,Z4722,(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨Z1194,(R (R Z3049 u115 115) u121 121),(R (R Z7553 u18 18) u82 82),Z1194⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3645,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u105 Z2170 105),Z4214,(R u105 Z2170 105),(R u105 Z2170 105)⟩⟩,⟨⟨(R u75 Z557 75),(R u113 Z2724 113),Z6810,(R u75 Z557 75)⟩,⟨(R u75 Z1396 75),Z3105,Z7774,(R u75 Z1396 75)⟩,⟨Z1834,Z3769,Z1834,Z1834⟩,⟨(R u48 Z2247 48),Z4302,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R Z2865 u24 24) u64 64),Z7097,(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1458 96),(R Z3233 u64 64),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3885,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u105 (R u77 Z2334 77) 105),Z4446,(R u105 (R u77 Z2334 77) 105),(R u105 (R u77 Z2334 77) 105)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11241 ok11241)
