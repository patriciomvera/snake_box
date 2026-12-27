import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 107760058925106) (lf 57349)) (node (lf 30239724216359) (lf 1135026963804553306) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906181) (lf 7822320302841473335342) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 1044912087283597324) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11611119757) (lf 963859940119330832) (lf 137447141720146) (lf 11611119757)) (node (lf 130854635823246) (lf 6641539518842936737816) (lf 130854635823246) (lf 130854635823246)) (node (lf 131406606491791) (lf 78067741761550) (lf 131406606491791) (lf 131406606491791)) (node (lf 16913170612) (lf 1062927584633438222) (lf 16913170612) (lf 16913170612))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 7822203199355556839452) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 8707502788712033533960) (lf 5973401673) (lf 5973401673)) (node (lf 2105597) (lf 82468875321366) (lf 2105597) (lf 2105597))) (node (node (lf 120409073901723) (lf 900818892459933748) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 7600896314765679738910) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1071931486024613896) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 130849265991716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1071984262045827122) (lf 1006706695)) (node (lf 89464347826477860678565896) (lf 7895891089861657165840) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593516738) (lf 9371873831031705026614) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856700463) (lf 8781325797102559870990) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113260302041231) (lf 810737553325326360) (lf 113260302041231) (lf 113260302041231)) (node (lf 11879686313) (lf 7379517368183718068248) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 88521021767706) (lf 16174948559) (lf 16174948559)) (node (lf 16711884985) (lf 8781325800401094754324) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782161559) (lf 1135014319085289502) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341811) (lf 9150422815860589019164) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 675614714251886600) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 1080963977066709046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 8855392005370522796062) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 8707529812508821061644) (lf 778273) (lf 778273)) (node (lf 3277107) (lf 108859570569252) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 8781713136357328388164) (lf 40134926082057)) (node (lf 3288703013) (lf 7822131135164449013776) (lf 3288703013) (lf 3288703013)) (node (lf 1062970472298791108) (lf 7896161336625625464904) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1144046262788145326) (lf 78068681326606) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 114910844559503) (lf 756694358065217564) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661720085) (lf 8855401009271242670104) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 1126007669787672644) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555311210682) (lf 891794094777843732) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 101715094462613) (lf 1144006675268616232) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107771) (lf 9371900838335818137628) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 74770146443272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 84667898560538) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550798350) (lf 954873085252239432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463588810756) (lf 7822239234749645635624) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810641) (lf 1071933684510392332) (lf 1810641) (lf 1810641)) (node (lf 3178821) (lf 5503336486) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1812062219) (lf 3473791) (lf 1062958371630317638) (lf 1812062219)) (node (lf 3288719399) (lf 8043681215233716191248) (lf 3288719399) (lf 3288719399)) (node (lf 100948774286038799349235726) (lf 9298239994716249522262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464106941382832) (lf 7453367389375915655182) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 9371657643955939688476) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 5239505895649074839560) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975227999) (lf 1071938082557280276) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50029725442059) (lf 1144008874291871788) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091037) (lf 7895963155152276619294) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 8560172030501967134728) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1125984577425653786) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 1144027565989544014) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 8855392010868080934952) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 8781532961585907662860) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 130849266352166) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1062958370958917682) (lf 1597587)) (node (lf 1324083581899038726) (lf 1135039060579942512) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 128107668906121) (lf 9371873826633658515502) (lf 128107668906121) (lf 128107668906121)) (node (lf 200119438671981) (lf 666610813532012558) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 43432789811215) (lf 1134996725959720976) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719377) (lf 7822131139562495524888) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1044923633766301710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827109511223) (lf 8781695092272004923406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 900809546275553310) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 8043591149838238384156) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 5682263782215928414216) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 891795194289471510) (lf 3195139) (lf 3195139))) (node (node (lf 981886983952629915) (lf 981883685752750132) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 9150422816960100646942) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 7231763265011608305676) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 5503336484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3375473) (lf 130849803452466) (lf 1543626759)) (node (lf 127555698294953) (lf 6862891436130552741904) (lf 127555698294953) (lf 127555698294953)) (node (lf 14832722117) (lf 9298239977124063477814) (lf 14832722117) (lf 14832722117)) (node (lf 140203907735783) (lf 8559982882616152113166) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 900809545872900120) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 8043618169236979400728) (lf 16174686377) (lf 16174686377)) (node (lf 1712273) (lf 129749620129825) (lf 1712273) (lf 1712273)) (node (lf 69827377979483) (lf 81366410887188) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963857191877664914) (lf 810740302842593320) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8254873627) (lf 7822320292945868685340) (lf 8254873627) (lf 8254873627)) (node (lf 1794139) (lf 8559964864919107715080) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 8560199059796312801302) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 900822190994817082) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548465) (lf 8855419026968287068190) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 675616915422625804) (lf 729169) (lf 729169)) (node (lf 3359031) (lf 129749620506660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 8707773038774536716358) (lf 110511187435657)) (node (lf 7315234853) (lf 7379454313390888255504) (lf 7315234853) (lf 7315234853)) (node (lf 1062970471896088716) (lf 9298122893429356281928) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225898279995991999184944) (lf 78070828810254) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7674638256168252850316) (lf 810737553593761820) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608667668) (lf 6420178592157042720796) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429617172) (lf 108859570569249) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020102025499227553852) (lf 1071938082557018132) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 119309428007063) (lf 837764099630121004) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 8855419025868775440412) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 1071931485487153160) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211543) (lf 84665751093274) (lf 3211543) (lf 3211543))) (node (node (lf 122606218076311) (lf 1080973872671359048) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 9371765736944066543656) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 76973733101580) (lf 1712289) (lf 1712289)) (node (lf 3162439) (lf 7919255590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033385995) (lf 878285499884830736) (lf 1062960569982271562) (lf 5033385995)) (node (lf 3154436111) (lf 8855391997673941401616) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 88520619204628) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 882783600209592334) (lf 974899) (lf 974899))) (node (node (lf 99516071190675) (lf 1080971123422527516) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 7600815248872875294748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 630578717978099720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711701987074490430) (lf 693636808537489430) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738740763) (lf 900815593925050414) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 6862963501421172195358) (lf 4228341791) (lf 4228341791)) (node (lf 2072797) (lf 8560181037701221892104) (lf 2072797) (lf 2072797)) (node (lf 3473693) (lf 891797396534116378) (lf 3473693) (lf 3473693))) (node (node (lf 270353) (lf 1080980469741125716) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 9298122875837170237480) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598065704) (lf 8560181039900245147660) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539279) (lf 1071984262045827110) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 2483101701) (lf 3178857) (lf 1044946171204288562) (lf 2483101701)) (node (lf 26940786663461) (lf 5756068777307456864272) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 9298122879135705120814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980517101) (lf 8781316789903305113614) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370651179753903570950) (lf 878287699444989976) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 9371657641756916432920) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 81372517908500) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 1071934784559497230) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856673923078) (lf 954870333990141982) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416622761) (lf 7896026204447548293148) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 666607517144612872) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 1062931982679687190) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 1144013272338382900) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 7822320294045380313118) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 8707502790911056789516) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 7919255588) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 891820486278299716) (lf 4764917767)) (node (lf 1044936280432255112) (lf 8043483056850111528976) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14832722061) (lf 8043735281518988918842) (lf 14832722061) (lf 14832722061)) (node (lf 140203907735727) (lf 78068681310222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849072140) (lf 981874339165716504) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3691421747) (lf 8855337958876459368472) (lf 3691421747) (lf 3691421747)) (node (lf 50033618231379) (lf 5503336481) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827243499579) (lf 1044916484390027284) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 900827139132686376) (lf 1253401) (lf 1253401)) (node (lf 104466222637210) (lf 9298059818845317169180) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626341195859) (lf 74769341120520) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211535) (lf 1071939182068908054) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 981886984287633466) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9298239963929923944478) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 693631313932140556) (lf 663585) (lf 663585)) (node (lf 3350935) (lf 1062977062656868388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109961364504713) (lf 3441021) (lf 1044943972181098566) (lf 109961364504713)) (node (lf 130304007577741) (lf 9297915697060171284496) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139599) (lf 9371909873022863589454) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192107241) (lf 882783596854001678) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7379409283991684235292) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 137447141425185) (lf 14832804037) (lf 14832804037)) (node (lf 16980599021) (lf 882786898744475668) (lf 16980599021) (lf 16980599021))) (node (node (lf 6789122479188201341064) (lf 927848737165393964) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107373) (lf 9298239962830412316700) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 891787497708077064) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 84670314496026) (lf 3326231) (lf 3326231))) (node (node (lf 122606218043535) (lf 1144024267454660680) (lf 122606218043535) (lf 122606218043535)) (node (lf 1468220762757849094) (lf 8855337967672552390696) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15436628130) (lf 76971317280780) (lf 15436628130) (lf 15436628130)) (node (lf 3342663) (lf 108857154650150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 15944059559941) (lf 756694357259911184) (lf 8781713139655863271498) (lf 15944059559941)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 1071945231127920648) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980582613) (lf 8781541969884674048014) (lf 16980582613) (lf 16980582613))) (node (node (lf 117108525703317) (lf 1144003926019784732) (lf 117108525703317) (lf 117108525703317)) (node (lf 12349530262) (lf 9297915703657241051164) (lf 12349530262) (lf 12349530262)) (node (lf 122060287959238) (lf 8781280757807751200776) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153061709118423230) (lf 82465922514966) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10404369013426366930954) (lf 963865988708352046) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341879) (lf 8043564129339985739806) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 909801899438981128) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 84670314856474) (lf 3408159) (lf 3408159))) (node (node (lf 1319057) (lf 981902377450422358) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 9372080988917983051816) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915945) (lf 909804096046317580) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424597) (lf 130849803452454) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 4630618117) (lf 3178861) (lf 129749620506674) (lf 4630618117)) (node (lf 57727112241161) (lf 6862873421732043227152) (lf 57727112241161) (lf 57727112241161)) (node (lf 181424653688842) (lf 8043618185729653817398) (lf 181424653688842) (lf 181424653688842)) (node (lf 138554573168812) (lf 675618012786769934) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 113810124972175) (lf 774708756306296856) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702701) (lf 8855193843688383250456) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 1044917583901630486) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445145505848) (lf 675621311321653268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421443301523) (lf 981891931754414110) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 9224038644374604775432) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 882787995840184342) (lf 3416479) (lf 3416479))) (node (node (lf 51129237069837) (lf 954863187500105782) (lf 51129237069837) (lf 51129237069837)) (node (lf 401441) (lf 8043708244528061857822) (lf 401441) (lf 401441)) (node (lf 778333) (lf 666609713215078412) (lf 778333) (lf 778333)) (node (lf 3244331) (lf 108857154650148) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3375481) (lf 1062957271447388228) (lf 13745036271621)) (node (lf 163830319906826) (lf 6420178585559972954128) (lf 163830319906826) (lf 163830319906826)) (node (lf 15906611397) (lf 9371927876426256826426) (lf 15906611397) (lf 15906611397)) (node (lf 140203773255855) (lf 1044913185855143950) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97316511015053) (lf 1135014318682636312) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 8855364980474223640600) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 7919255585) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204578660539) (lf 1044916484390043668) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210772) (lf 981877088682983464) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 8855364982673246896156) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 1044909887320260616) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 1071939182606008342) (lf 3408145) (lf 3408145))) (node (node (lf 34636696870927) (lf 1135009371618508858) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663171) (lf 7822203205952626606120) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 882782497342259212) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 1126029657402867748) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1126008766681727046) (lf 1006739467)) (node (lf 129754184654988) (lf 8043618164838932889616) (lf 129754184654988) (lf 129754184654988)) (node (lf 43435743043599) (lf 9371909876321398472788) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856721) (lf 1044913185855258638) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161715) (lf 8043492070646436053020) (lf 65425170161715) (lf 65425170161715)) (node (lf 990910679573102740) (lf 1126029660020228204) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16980484317) (lf 891794097999233044) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269787) (lf 981879287706239020) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 6862945487022662680606) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1062924286098292744) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 84667898675226) (lf 3473689) (lf 3473689))) (node (node (lf 8191075032088930599054) (lf 1080977171206242382) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035941177416278210) (lf 8855364989270316662824) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1908841) (lf 76973733199884) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 1071967769371164710) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9887652997285959254020) (lf 819744752043212816) (lf 127551268520018) (lf 9887652997285959254020)) (node (lf 130854635831471) (lf 8043483061248158040088) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405532717199) (lf 666609719321985036) (lf 131405532717199) (lf 131405532717199)) (node (lf 16913465556) (lf 8707773007988211138574) (lf 16913465556) (lf 16913465556))) (node (node (lf 954848893111279762) (lf 878296495940796446) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655849) (lf 8043555121041219354652) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962077846) (lf 639585917232857096) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1056893) (lf 1044917583901655062) (lf 1056893) (lf 1056893))) (node (node (lf 120407194837147) (lf 1135002774548742190) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 7600878300367170224158) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 74774710206472) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 3355754532) (lf 3522847) (lf 3522847))) (node (node (lf 1315079681447624741) (lf 1135024766928781398) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107668906183) (lf 7896161321232462676012) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 1071933684510769164) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424599) (lf 107757643006002) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 909835981346619442) (lf 90117)) (node (lf 25841275035655) (lf 1144034163059310682) (lf 25841275035655) (lf 25841275035655)) (node (lf 119310502109321) (lf 8855337970971087274030) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129196200) (lf 8781713105571002810380) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 94568470151309) (lf 981874338628845584) (lf 1071984262582747240) (lf 94568470151309)) (node (lf 1450033) (lf 6862900447727854010392) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 88520215805966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1071934784022396942) (lf 8523817079) (lf 8523817079))) (node (node (lf 17044108140551) (lf 819744752982736926) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825541145) (lf 7895990175650529263644) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 8781289765007005958152) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 1044917583901671446) (lf 2105593) (lf 2105593))) (node (node (lf 120409073868947) (lf 927840490224205876) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 7822257243650597011486) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 5682236762817187397644) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 7919157284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3244399) (lf 127551268519986) (lf 1543577607)) (node (lf 128104984289417) (lf 9297843639466133225488) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027415749) (lf 7896161326730020814902) (lf 14027415749) (lf 14027415749)) (node (lf 69826438094895) (lf 675618017350172686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113261375783055) (lf 819744752580083736) (lf 113261375783055) (lf 113261375783055)) (node (lf 11879686289) (lf 7600878297068635340824) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 1125988427864424474) (lf 14027448465) (lf 14027448465)) (node (lf 1153058409375531192) (lf 675621315885056020) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100615985488019) (lf 1144003926154002462) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341787) (lf 9297996768450533867548) (lf 4228341787) (lf 4228341787)) (node (lf 14564270233) (lf 7305586267904576503816) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 8781541974282720559126) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 1116992774085738550) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564849) (lf 9298113863140357341214) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 666609718583787532) (lf 761945) (lf 761945)) (node (lf 3309875) (lf 111056177938468) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 1071964471373447236) (lf 79791760605864921497911300)) (node (lf 7315267629) (lf 7895918111459421437968) (lf 7315267629) (lf 7315267629)) (node (lf 990906280788394124) (lf 8855392028460266979400) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1144045712428351662) (lf 882783596853903374) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 97316510998665) (lf 774708756574732316) (lf 97316510998665) (lf 97316510998665)) (node (lf 93089501971846011145191444) (lf 9298239960631389061144) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544200349672429731908) (lf 108857154650145) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139654822838458) (lf 909808493555761172) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 119307280507029) (lf 783720904101576748) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 8043744272225569259548) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 882780298319020040) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178773) (lf 1062934181702828058) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614550765582) (lf 963880282359513160) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521409540) (lf 7896026211044618059816) (lf 178126521409540) (lf 178126521409540)) (node (lf 1810593) (lf 76969169698828) (lf 1810593) (lf 1810593)) (node (lf 3195205) (lf 127550328553510) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122891) (lf 3506559) (lf 1071965570885075014) (lf 122891)) (node (lf 3288719375) (lf 8855337954478412857360) (lf 3288719375) (lf 3288719375)) (node (lf 100949364644900102929465358) (lf 9372081014206750490710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818463007429755056) (lf 882783597793673230) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182981059645284720644) (lf 981874339434151964) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424633159703) (lf 6715371533333206204444) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 5460866824533992112136) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634747966) (lf 81371779973140) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50031738724379) (lf 810743601377476654) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8043537107742221467678) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 8707745983091911983112) (lf 1810645) (lf 1810645)) (node (lf 3375389) (lf 882790194863439898) (lf 3375389) (lf 3375389))) (node (node (lf 270367) (lf 963886879429279828) (lf 270367) (lf 270367)) (node (lf 48933166964805) (lf 9298113868637915480104) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068098120) (lf 882782500697964556) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359055) (lf 7919517734) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13020446866) (lf 3490145) (lf 1071965570347876402) (lf 13020446866)) (node (lf 1324087979945549830) (lf 1144046257687216240) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8560262142083443769540) (lf 7896161322331974303790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639378441600868396) (lf 7305577264003856629774) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863553039) (lf 1135014318145765392) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703087) (lf 7895918115857467949080) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 1071934784021995534) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440148023) (lf 1044913186795225102) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650327047) (lf 900827138461597726) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639145) (lf 7379517370382741323804) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 666607514057605128) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 909809593067388950) (lf 3227907) (lf 3227907))) (node (node (lf 981886983818403986) (lf 1080962877555081268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 7305550241306580729868) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 127550328553508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 137447141720114) (lf 2617368583)) (node (lf 127555161366664) (lf 7379400270195359711248) (lf 127555161366664) (lf 127555161366664)) (node (lf 15906463941) (lf 9372026953419035902006) (lf 15906463941) (lf 15906463941)) (node (lf 132507192058063) (lf 8781343811501069385742) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9346855575561) (lf 927831143637172248) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 7600959361861928157208) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 137447141048353) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979451) (lf 81367216193556) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386017198226) (lf 819747502097350696) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665754) (lf 7896107269240841109532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 675614718815289352) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 909809596020375574) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 927843788759089210) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548449) (lf 9150566932148176764958) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 675616917838544908) (lf 1056857) (lf 1056857)) (node (lf 3424567) (lf 130849266352164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 8781560015069509140550) (lf 110512261177481)) (node (lf 7315365933) (lf 7600815242275805528080) (lf 7315365933) (lf 7315365933)) (node (lf 1062970472298741900) (lf 9298239987019668127816) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 111225898279995991998988336) (lf 1044913185855160334) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674638256168252850312) (lf 819744752848519196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622741) (lf 6641539521041959993372) (lf 12416622741) (lf 12416622741)) (node (lf 14564368581) (lf 127550328815649) (lf 14564368581) (lf 14564368581)) (node (lf 14020102025499227422780) (lf 81371779710996) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 101715094446217) (lf 900814494413422636) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 9150566931048665137180) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 74774709846024) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227927) (lf 891797393312628762) (lf 3227927) (lf 3227927))) (node (node (lf 105014032031887) (lf 1117002669690388552) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 8043618178033072422952) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 882782497342373900) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 1044942872669356070) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 734172510832263184) (lf 111058593923146) (lf 614411)) (node (lf 7449468967) (lf 9298122862643030704144) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967751) (lf 137449759055994) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007699) (lf 7453376396575170412558) (lf 1007699) (lf 1007699))) (node (node (lf 117108257235091) (lf 1116982328255512604) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465954168982) (lf 7822176177757792567324) (lf 104465954168982) (lf 104465954168982)) (node (lf 103367511432038939215052822) (lf 7231754255613330292744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578824415) (lf 693636809342795798) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 50031738707979) (lf 927837191689322542) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 8043555122140730982430) (lf 8523341883) (lf 8523341883)) (node (lf 1810589) (lf 891787500929466376) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 9224263834251578359834) (lf 3490077) (lf 3490077))) (node (node (lf 1319071) (lf 1117009266760155220) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 9371909852132142661672) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 8707754992490189996044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342675) (lf 127551268519974) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 4630585349) (lf 3211625) (lf 1071967769371164722) (lf 4630585349)) (node (lf 31338833174565) (lf 5829855753602429288464) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 9371909855430677545006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091565) (lf 5682272792713718054926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81605370723237347941498886) (lf 734173610880778264) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288670225) (lf 6715371531134182948888) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 909815645347594260) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 1125977980356444174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777031044749778950) (lf 963859941058854942) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622745) (lf 8043600157037493141532) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 8559955857719852957704) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 1071939182068645910) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025429) (lf 837769597188259894) (lf 33537051025429) (lf 33537051025429)) (node (lf 499761) (lf 7896107270340352737310) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 8781289767206029213708) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 137447141163044) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 909834882371895364) (lf 4765048839)) (node (lf 3959808045) (lf 8855139796094808195088) (lf 3959808045) (lf 3959808045)) (node (lf 15906463885) (lf 8855419042361449857082) (lf 15906463885) (lf 15906463885)) (node (lf 132507191861423) (lf 891790796242845710) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072136) (lf 1080953530968047640) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3959857203) (lf 9298059816646293913624) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 10805198898) (lf 5839167571) (lf 5839167571)) (node (lf 140204713140443) (lf 1062930883167944724) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 13745439023113) (lf 927833893154439208) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451705696443) (lf 9371846795140289593372) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909840411) (lf 74770146426888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 82471291600918) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 981891933633462330) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 9372026940224896368670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 8707556834106585333772) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375425) (lf 1071984262045827108) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109962438246537) (lf 3473789) (lf 1062958370959016006) (lf 109962438246537)) (node (lf 130304812884109) (lf 7379481334988652527632) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 9298239990318203011150) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107185) (lf 891790796242960398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 900809546141335580) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796967) (lf 7600770212876601507868) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 137449758998610) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599005) (lf 7453376399873705295892) (lf 16980599005) (lf 16980599005))) (node (node (lf 7969822190145161576596) (lf 954857689941966892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107357) (lf 9372026939125384740892) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 909801896485994504) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 1125984577425555482) (lf 3375385) (lf 3375385))) (node (node (lf 122608365592727) (lf 954876383787122766) (lf 122608365592727) (lf 122608365592727)) (node (lf 118211393167559) (lf 9298059825442386935848) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 1044912086343630860) (lf 16040927463) (lf 16040927463)) (node (lf 3457353) (lf 1071965570347876390) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740152582149) (lf 774708755769425936) (lf 1071967769908330570) (lf 24740152582149)) (node (lf 91277957943850287122137102) (lf 6862891440528599253016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717255) (lf 88519813808136) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582581) (lf 891790799464349710) (lf 16980582581) (lf 16980582581))) (node (node (lf 117110136316053) (lf 756694358199435294) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752183446) (lf 9371702679952213475356) (lf 12752183446) (lf 12752183446)) (node (lf 999917878962077846) (lf 630578722541502472) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9445881521099197104318) (lf 82466727821334) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10404369013426501148682) (lf 981880387217866798) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228243487) (lf 6862999530218191224862) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 1044909887320637448) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 1125984577425915930) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 1080981569252753494) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 9297942734051098345516) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 8781559983183671934988) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490133) (lf 1126030756914511910) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 2483200005) (lf 3244397) (lf 130849266352178) (lf 2483200005)) (node (lf 26940786647049) (lf 7379382255796850196496) (lf 26940786647049) (lf 26940786647049)) (node (lf 181425458995210) (lf 7896107283534492270646) (lf 181425458995210) (lf 181425458995210)) (node (lf 1957999) (lf 7305586271203111387150) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 878296495538143256) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702697) (lf 9297915701458217795608) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 82471291199510) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070709319761976) (lf 7305586274501646270484) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 100615582834835) (lf 1080953531370700830) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622809) (lf 7822257242551085383708) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 5682272789415183171592) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 8781532967083465801750) (lf 3449251) (lf 3449251))) (node (node (lf 85835946946058649289785356) (lf 963870386754863158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1056817) (lf 9371873817837565493278) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 666609714020384780) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 1044943972181000228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 1071964470836346948) (lf 22541666230281)) (node (lf 163831125213194) (lf 6641539514444890226704) (lf 163831125213194) (lf 163831125213194)) (node (lf 14832672909) (lf 7822347338732888768584) (lf 14832672909) (lf 14832672909)) (node (lf 1144046262788341966) (lf 1062927584633061390) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114908697059469) (lf 1144003925751349272) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 7896161310237346398232) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 10805493810) (lf 1744981) (lf 1744981)) (node (lf 139654890217690) (lf 1071938082556919828) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 84628054252200188107210760) (lf 1080956280485314600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 7896161312436369653788) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 1071931485487136776) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 1125982378402955286) (lf 3440913) (lf 3440913))) (node (node (lf 52228882915343) (lf 1144016570873266234) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 9297942731852075089960) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 891789696731217932) (lf 2105567) (lf 2105567)) (node (lf 3506497) (lf 130849803452452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812045835) (lf 3383707) (lf 8707908146763358076998) (lf 1812045835)) (node (lf 129754989961356) (lf 7600959357463881646096) (lf 129754989961356) (lf 129754989961356)) (node (lf 61028197556239) (lf 9298239993616737894484) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057856689) (lf 1062927584633176078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190542357) (lf 954852741669879836) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 8855148809891132719132) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 130849803452449) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 909808494092828692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 32437673631771) (lf 1080958479508570156) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 7379454321087469649950) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1071931485487251464) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 1062934181702942746) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104918) (lf 1117005968225271886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575462789314) (lf 9298086847040151207976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642313) (lf 1125976880844259340) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195211) (lf 111058593857574) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95118293082253) (lf 837759150552727568) (lf 1071986461069115474) (lf 95118293082253)) (node (lf 130853696299150) (lf 6198817661073102192664) (lf 130853696299150) (lf 130853696299150)) (node (lf 131406606491847) (lf 76968230133772) (lf 131406606491847) (lf 131406606491847)) (node (lf 16913465524) (lf 8781559984283183562766) (lf 16913465524) (lf 16913465524))) (node (node (lf 954862087250813074) (lf 783715955963707422) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 122060220711062) (lf 7305550239107557474312) (lf 122060220711062) (lf 122060220711062)) (node (lf 1056889) (lf 82471291224086) (lf 1056889) (lf 1056889))) (node (node (lf 102814874558611) (lf 1144009973803499566) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 7822239229252087496734) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 8707908112678497615880) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 107756703236132) (lf 3178789) (lf 3178789))) (node (node (lf 1315075283132653572) (lf 1144031964036055126) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119310502125705) (lf 7822239238048180518958) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 76973733462028) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359067) (lf 1044942872669356082) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 141837671120900) (lf 3408225) (lf 108857154650162) (lf 141837671120900)) (node (lf 30239321546759) (lf 1117024659922944112) (lf 30239321546759) (lf 30239321546759)) (node (lf 128106595131529) (lf 9298059828740921819182) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1062926485793112076) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 1071986461606002796) (lf 1171471)) (node (lf 3288719405) (lf 7379409281792660979736) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 891801246435426318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 78073245089806) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650343447) (lf 837759151492251678) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 8043564128240474112028) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 639585921796259848) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 82471291240470) (lf 2105585) (lf 2105585))) (node (node (lf 837756402579759250) (lf 954862087988478004) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325175) (lf 8043618172535514284062) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 639588115316588556) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 107756703334436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 129750291808306) (lf 2617319431)) (node (lf 128105521160329) (lf 5829873768000938803216) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513099) (lf 9298113876334496874550) (lf 15906513099) (lf 15906513099)) (node (lf 1648379043718479918) (lf 693632411296284686) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927837191354318991) (lf 837759151089598488) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686381) (lf 9297978751853001097240) (lf 16174686381) (lf 16174686381)) (node (lf 1712329) (lf 3355738145) (lf 1712329) (lf 1712329)) (node (lf 2056315) (lf 693635709831168020) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840795) (lf 9371783744745506291740) (lf 3959840795) (lf 3959840795)) (node (lf 16711884953) (lf 7453160220494521352200) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 891795197510860822) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 1135007172595253302) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564833) (lf 9298122870339612098590) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 675616913275142156) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 1071967769371164708) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 909835981883523142) (lf 79791760605869319544422404)) (node (lf 4094009381) (lf 8043492064049366286352) (lf 4094009381) (lf 4094009381)) (node (lf 1062963874826322060) (lf 9298113886230101524552) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1974385) (lf 891790796242862094) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559497) (lf 783715955829489692) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363464596172608782372) (lf 6198817663272125448220) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544200349672429731860) (lf 108860308865094) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2072701) (lf 81369363791892) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 810742501865848876) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 8855401011470265925660) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 891787497707978760) (lf 138003676356811) (lf 138003676356811)) (node (lf 3277077) (lf 84670314479642) (lf 3277077) (lf 3277077))) (node (node (lf 87421577519247) (lf 963880284506996808) (lf 87421577519247) (lf 87421577519247)) (node (lf 14295834821) (lf 8855256902879259574312) (lf 14295834821) (lf 14295834821)) (node (lf 1777873) (lf 76971317182476) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 129749620244518) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033287691) (lf 3539327) (lf 1126008766682021958) (lf 5033287691)) (node (lf 61026184060967) (lf 9298059812248247402512) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 9372081028500401651824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007735) (lf 8560172033800502018062) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645553156100) (lf 981891931620196380) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855654) (lf 6862945485923151052828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 630578717038575624) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 8781695095570539806740) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673615371) (lf 819750800632234030) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341815) (lf 8855193846986918133790) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 8781532959386884407304) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 7453376403172240179226) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 963886881576763476) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 9371900844932887904296) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098088) (lf 7453376395475658784780) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457359) (lf 137447141425190) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 108859570569266) (lf 872488965)) (node (lf 1324087980348203014) (lf 1144050655733727352) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7969930299079227113608) (lf 9298113871936450363438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 200118633340972) (lf 7453151216593801478158) (lf 200118633340972) (lf 200118633340972))) (node (node (lf 43433863667727) (lf 1144003925214478352) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288703017) (lf 8043492068447412797464) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 88520216461326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800663) (lf 8781713106670514438158) (lf 8523800663) (lf 8523800663))) (node (node (lf 47830836371463) (lf 927831144039825438) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639129) (lf 7600878299267658596380) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 666607514191822856) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 82468875419670) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952621714) (lf 1116991674574110772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516145) (lf 9371783745845017919518) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 7453124193896525578252) (lf 14967038159) (lf 14967038159)) (node (lf 3260711) (lf 129749620244516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3441009) (lf 891820483862380612) (lf 4764852231)) (node (lf 127555698237576) (lf 7600761199080276983824) (lf 127555698237576) (lf 127555698237576)) (node (lf 13624713357) (lf 8043681238323460374586) (lf 13624713357) (lf 13624713357)) (node (lf 132507192058031) (lf 693632415859687438) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361882121) (lf 954852741401444376) (lf 44531361882121) (lf 44531361882121)) (node (lf 8855234388183685070992) (lf 7822320290746845429784) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027399313) (lf 3355754529) (lf 14027399313) (lf 14027399313)) (node (lf 68727731871803) (lf 882786895388770324) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 837761900606865448) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001394393243) (lf 8043681221830785957916) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398212635) (lf 9224047651573859532808) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 1044917583902031894) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 954865386523361338) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 9298140884738121613342) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 693631310845132812) (lf 729121) (lf 729121)) (node (lf 3522871) (lf 7919517732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 909835984299442246) (lf 110512261243017)) (node (lf 7315234829) (lf 7895963147455695224848) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 8855392031758801862734) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 1071934784022036494) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252833928) (lf 878301993364799516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058197) (lf 6715326497336932417564) (lf 12685058197) (lf 12685058197)) (node (lf 119311307415701) (lf 10805493842) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672121417788) (lf 882786896328556564) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119307280490633) (lf 900827139401121836) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 9298140883638609985564) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253801626) (lf 1125974681820905480) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 909811792090546202) (lf 3277079) (lf 3277079))) (node (node (lf 122606218076303) (lf 1135017068199903304) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468216364308684806) (lf 7600959370658021179432) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1892547) (lf 891789696731332620) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 1071964470836232230) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 734173610343907344) (lf 8781695125257353756746) (lf 1155085)) (node (lf 7449468943) (lf 9298239956233342550032) (lf 7449468943) (lf 7449468943)) (node (lf 114912858267791) (lf 630578723279699976) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007667) (lf 891790797048430606) (lf 1007667) (lf 1007667))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 99516339626131) (lf 99516339626131)) (node (lf 12752191671) (lf 7895963154052764991516) (lf 12752191671) (lf 12752191671)) (node (lf 119311441649815) (lf 630578720125583368) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578824383) (lf 693636811490279446) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10404224882845128286218) (lf 927848737299611694) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309039) (lf 6862972508620426952734) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 909801897023062024) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 909811795043631130) (lf 3522845) (lf 3522845))) (node (node (lf 1319069) (lf 1135023665269669972) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 9298239969427482083368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 8781541968785162420236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 1071986461069115430) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1409392645) (lf 3309929) (lf 111058593857586) (lf 1409392645)) (node (lf 22542605918217) (lf 6346364587667236257808) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 9298239972726016966702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177901) (lf 675618011847245838) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044522893318) (lf 878288798956634136) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703081) (lf 7822176175558769311768) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1125988427461771284) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 675621310382129172) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238889312262) (lf 963877533244899358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 8855256896282189807644) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 8707529810309797806088) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 82471291338774) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069845) (lf 900819991971561526) (lf 51129237069845) (lf 51129237069845)) (node (lf 466993) (lf 8043681222930297585694) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 639588120819515404) (lf 14966972575) (lf 14966972575)) (node (lf 3162411) (lf 1044942872669356068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3539313) (lf 909834884787814468) (lf 1122313)) (node (lf 3154485259) (lf 6198817656675055681552) (lf 3154485259) (lf 3154485259)) (node (lf 14027366541) (lf 9150566947541339553850) (lf 14027366541) (lf 14027366541)) (node (lf 140203773452495) (lf 909805195020763150) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82209907429036952849055752) (lf 1116982327987077144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959873587) (lf 7822347312344609701912) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 8657715250) (lf 6107603027) (lf 6107603027)) (node (lf 140204713140411) (lf 1071938082556903444) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84626873552489231146975240) (lf 954855490918711336) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 137451571470490) (lf 7896134290838605381660) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694859) (lf 882780298319003656) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293455) (lf 1044917584841736214) (lf 3293455) (lf 3293455))) (node (node (lf 34636696870935) (lf 1080966176089964602) (lf 34636696870935) (lf 34636696870935)) (node (lf 1614019) (lf 6715398561528040243240) (lf 1614019) (lf 1614019)) (node (lf 1827037) (lf 9224065668171392303116) (lf 1827037) (lf 1827037)) (node (lf 3408193) (lf 127551268519972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109962438312073) (lf 3506557) (lf 1071965570347974726) (lf 109962438312073)) (node (lf 103365905588364) (lf 9297942718657935556624) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534087) (lf 8855401042256591503444) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192074449) (lf 909805195020877838) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84672462880915) (lf 900827138327379996) (lf 84672462880915) (lf 84672462880915)) (node (lf 31339772698647) (lf 7822131141761518780444) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 127551268519969) (lf 14832803989) (lf 14832803989)) (node (lf 16980598973) (lf 891794095583313940) (lf 16980598973) (lf 16980598973))) (node (node (lf 7969822190145161576584) (lf 963864889196724268) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 6420223629252828135454) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 74772294025224) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 882790193923768346) (lf 3408153) (lf 3408153))) (node (node (lf 122608365592719) (lf 963883580894396494) (lf 122608365592719) (lf 122608365592719)) (node (lf 127007486189767) (lf 7822347321140702724136) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 1062926485121548300) (lf 15638257863) (lf 15638257863)) (node (lf 3490121) (lf 108859570569254) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957921293) (lf 783715955024183312) (lf 1062977062656868434) (lf 24740957921293)) (node (lf 131403519221903) (lf 7822122132363240767512) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1125988426656464904) (lf 113813078204559) (lf 113813078204559)) (node (lf 16711852213) (lf 909805195557945358) (lf 16711852213) (lf 16711852213))) (node (node (lf 117110136348821) (lf 878294296917508126) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 122060287959190) (lf 639585916293333000) (lf 122060287959190) (lf 122060287959190)) (node (lf 1153061708313116862) (lf 891795194289356822) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 87421711769747) (lf 1080959579020197934) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341871) (lf 8043591150937750011934) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 1062924286098554888) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 9224434971037418749978) (lf 3473695) (lf 3473695))) (node (node (lf 24741763391493) (lf 1117010366271782998) (lf 24741763391493) (lf 24741763391493)) (node (lf 110514274869385) (lf 6862999537914772619308) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 1044912086343893004) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539285) (lf 891820483057057842) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 4630683653) (lf 3309933) (lf 7919517746) (lf 4630683653)) (node (lf 57727112224777) (lf 7600743184681767469072) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290619402) (lf 7822347328837284118582) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826572574799) (lf 7453160223793056235534) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198828687) (lf 783715955561054232) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 7895981166252251250712) (lf 11879702673) (lf 11879702673)) (node (lf 1712335) (lf 84664811528218) (lf 1712335) (lf 1712335)) (node (lf 16712016089) (lf 675621313469136916) (lf 16712016089) (lf 16712016089))) (node (node (lf 100615985504407) (lf 1116982328389730334) (lf 100615985504407) (lf 100615985504407)) (node (lf 9150418326558640242840) (lf 8043618171436002656284) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885013) (lf 675614713312362504) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 882787998256103446) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 963877534855512118) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 7896161313535881281566) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 666609716167868428) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 1062958370958917668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 107760059039812) (lf 40133852274697)) (node (lf 163831125229578) (lf 6862900443329807499280) (lf 163831125229578) (lf 163831125229578)) (node (lf 15906414733) (lf 8855365006862502707272) (lf 15906414733) (lf 15906414733)) (node (lf 1144046262788341934) (lf 1071934784022020110) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 97316511015049) (lf 734173611149213724) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661834789) (lf 8855392002071987912728) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369429) (lf 17247944754) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654890217658) (lf 81371779612692) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 84628054252200188107194376) (lf 1116985077504344104) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 8043735265026314502172) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961290) (lf 74774709829640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457297) (lf 882790193923653658) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431771) (lf 927851485340483656) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734143692805) (lf 9371729708147047514152) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826977) (lf 76971317166092) (lf 1826977) (lf 1826977)) (node (lf 3522881) (lf 107756703334438) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 3408255) (lf 8781695123058330501190) (lf 106507)) (node (lf 1062952877965025420) (lf 7822320286348798918672) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 9372026969911710318676) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464107210014928) (lf 1071934784022134798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258023) (lf 9150296715071022415900) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 1126030759531855982) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 909808496508747796) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 1116987276527599660) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 7600815249972386922526) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 74774709944328) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 1071941381091901466) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627843104910) (lf 1135020366734786638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575865442498) (lf 9371873823335123632168) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 882782498282045452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 1126010965704917030) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10537279629) (lf 900809545336029200) (lf 129750291808338) (lf 10537279629)) (node (lf 1071961176731410574) (lf 6346391613663047041048) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439662223) (lf 882794047046451212) (lf 122609439662223) (lf 122609439662223)) (node (lf 138555109834932) (lf 909805197973864462) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 954862087519248530) (lf 878297595452440606) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639543) (lf 6862972507520915324956) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 639585919380340744) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 82466727837718) (lf 1056881) (lf 1056881))) (node (node (lf 120407060603027) (lf 819754099167117364) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 9297978755151535980574) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 8781695088973470040072) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 5503238180) (lf 3195173) (lf 3195173))) (node (node (lf 1315079681179164676) (lf 1080983768276009050) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595147913) (lf 8043618181331607306286) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 8707908114877520871436) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391835) (lf 1062957271447273522) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1335443) (lf 3440993) (lf 1044943972181000242) (lf 1335443)) (node (lf 30239724199943) (lf 1135039058432458864) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035209) (lf 9298086850338686091310) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 1071933685047869452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 1116982327450206224) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719401) (lf 7600770210677578252312) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 88520216166414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69827109511255) (lf 8707908115977032499214) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 878304192522305566) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 5534689829625983565832) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 882787994900512790) (lf 3162371) (lf 3162371))) (node (node (lf 981871590655615122) (lf 963869287243235380) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 8855274911780210950174) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 639588116256112652) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 108856349179940) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 1126029657402867762) (lf 4764803079)) (node (lf 101166882300040) (lf 6198808649475800924176) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027415693) (lf 9371900852629469298742) (lf 14027415693) (lf 14027415693)) (node (lf 1648386740299874350) (lf 693632413443768334) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113261375897743) (lf 878304192119652376) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879653521) (lf 9371765728147973521432) (lf 11879653521) (lf 11879653521)) (node (lf 1974481) (lf 107756703219745) (lf 1974481) (lf 1974481)) (node (lf 8523849851) (lf 693635711978651668) (lf 8523849851) (lf 8523849851))) (node (node (lf 819742003801809042) (lf 783718705078321192) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8254873651) (lf 7600959364060951412764) (lf 8254873651) (lf 8254873651)) (node (lf 9150562459341049888920) (lf 675614716399370248) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326217) (lf 909809593604456470) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 1144014371850010678) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548473) (lf 9371909846634584522782) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 7231799293808627335180) (lf 1056861) (lf 1056861)) (node (lf 3424565) (lf 1126010965704917028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 8560199086184591867974) (lf 92919001391241)) (node (lf 3020201997) (lf 9297870661063897497616) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472298791052) (lf 8855401035659521736776) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 62129856946281) (lf 909805195020779534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674566190327676371080) (lf 878297595318222876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363464596172608782356) (lf 6346391615862070296604) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12544200348022960848916) (lf 1044943972181000225) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020102025499227553884) (lf 1044916484390141972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 119307280507017) (lf 819749701120606252) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 9298122869240100470812) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 1044909887320277000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 1125984577425539098) (lf 3326229) (lf 3326229))) (node (node (lf 105014032031895) (lf 981894680869027912) (lf 105014032031895) (lf 105014032031895)) (node (lf 116561655931074) (lf 9297978760649094119464) (lf 116561655931074) (lf 116561655931074)) (node (lf 1777825) (lf 1044912086343532556) (lf 1777825) (lf 1777825)) (node (lf 3342661) (lf 130849266090022) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 734170311808974864) (lf 1044946171204354122) (lf 221195)) (node (lf 4228243495) (lf 9298086833846011674640) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300615) (lf 88520216551438) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 8781532962685419290638) (lf 974931) (lf 974931))) (node (node (lf 86321931657363) (lf 1080953531236483100) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 7379454319987958022172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 630578717172793352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457138711704186097745982) (lf 1071938083094380564) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859659787) (lf 837765199141748782) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341807) (lf 9297915704756752678942) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 891787498513547272) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 891797394118197274) (lf 3440925) (lf 3440925))) (node (node (lf 270361) (lf 981901277938794580) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 8855401018067335692328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 891789697536802828) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490127) (lf 1062977062656868390) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 111056177938482) (lf 1409359877)) (node (lf 1384489) (lf 1144052854756982908) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9371900848231422787630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 200119438647340) (lf 666610815679496206) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 81604190059559036492267526) (lf 734172511369134104) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288702993) (lf 9297870665461944008728) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 81367216168980) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1062927585304739854) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 954852741804097566) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 7822239228152575868956) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 666607514997129224) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 1044917583901769750) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 516129) (lf 7600959365160463040542) (lf 516129) (lf 516129)) (node (lf 17114587351) (lf 639588118403596300) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 130849266090020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 8781541999571487998020) (lf 2617434119)) (node (lf 1044936280432255112) (lf 7895909104260166680592) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15906611403) (lf 8043708259921224646714) (lf 15906611403) (lf 15906611403)) (node (lf 140203907735759) (lf 78067876003854) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907356971112272592904) (lf 963859940656201752) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 7896107267041817853976) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 7919157281) (lf 16174948497) (lf 16174948497)) (node (lf 8523833403) (lf 81369363677204) (lf 8523833403) (lf 8523833403))) (node (node (lf 963870386419851410) (lf 900812295390167080) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001528610971) (lf 8855337961075482624028) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 8559982879317617229832) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326221) (lf 1062931982679949334) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 963872585778118714) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 9371927861033094037534) (lf 1515681) (lf 1515681)) (node (lf 1056849) (lf 693631311784656908) (lf 1056849) (lf 1056849)) (node (lf 3391803) (lf 137447141425188) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92369178460297) (lf 3416479) (lf 9224281872839343685702) (lf 92369178460297)) (node (lf 59926403915789) (lf 8855193839290336739344) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 9298122896727891165262) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279994892218925104) (lf 78073244729358) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 10134659219) (lf 10134659219)) (node (lf 103366442524820) (lf 6862900449926877265948) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564368533) (lf 17247944786) (lf 14564368533) (lf 14564368533)) (node (lf 14020102025498287898684) (lf 8781532965983954173972) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 119309428007049) (lf 927836092177694764) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107381) (lf 9371927859933582409756) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 882780298319118344) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 84667898576922) (lf 3293463) (lf 3293463))) (node (node (lf 105014031999119) (lf 1135017070347386952) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762355195910) (lf 7896107275837910876200) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1892515) (lf 909804095509250060) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 107760058925094) (lf 3293511) (lf 3293511)))) (node (node (node (lf 24740152582155) (lf 878288798419763216) (lf 1044946172144058442) (lf 24740152582155)) (node (lf 61027123585063) (lf 5829873772398985314328) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967695) (lf 666607520298729480) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 8707754993589701623822) (lf 679987) (lf 679987))) (node (node (lf 99516339658901) (lf 1135014318951071772) (lf 99516339658901) (lf 99516339658901)) (node (lf 104465954168982) (lf 8043537106642709839900) (lf 104465954168982) (lf 104465954168982)) (node (lf 122609976533143) (lf 8559919828922833928200) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578693311) (lf 693636813906198550) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10404368998033204142090) (lf 954858789453594670) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309023) (lf 7379481342685233922078) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 8707773004689676255240) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1044919782925287450) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 1135023667417153620) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 9372026945722454507560) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 891789699952721932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 129750291808294) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 2483134469) (lf 3342697) (lf 127550328815666) (lf 2483134469)) (node (lf 57727112241189) (lf 6420151563962208682000) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 8043618184630142189620) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 675618011981463566) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938927759) (lf 756694357796782104) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703057) (lf 7895963151853741735960) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 82465788272662) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710259286072) (lf 675621310516346900) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777044239291965446) (lf 981874339568369694) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 666607519560531976) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025421) (lf 927841589735833654) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 8855337962174994251806) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 666609713080860684) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 1071964470836232228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 1044942872669470788) (lf 13745036271623)) (node (lf 1342104577880981514) (lf 6346391609265000529936) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 15906513037) (lf 9298140900131284402234) (lf 15906513037) (lf 15906513037)) (node (lf 140203773452463) (lf 78070828793870) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 1134996726496591896) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378133375436881971) (lf 7896134288639582126104) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6107619411) (lf 17247649842) (lf 6107619411) (lf 6107619411)) (node (lf 139105067032763) (lf 81371779596308) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054144109948558278664) (lf 963862690173468712) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 137451705688218) (lf 8043708243428550230044) (lf 137451705688218) (lf 137451705688218)) (node (lf 50033349713947) (lf 891787497707962376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375377) (lf 1062931983351250966) (lf 3375377) (lf 3375377))) (node (node (lf 52228882915351) (lf 1116994973108994106) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630403) (lf 7379481348182792060968) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 76969169682444) (lf 1827033) (lf 1827033)) (node (lf 3440961) (lf 129750291808292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294652559497) (lf 3539325) (lf 108859570667590) (lf 900812294652559497)) (node (lf 129754989985965) (lf 9297978747454954586128) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197556295) (lf 9298122900026426048596) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191877809) (lf 78070828908558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 927831143905607708) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 7895918118056491204636) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295802005) (lf 1126027460996972648) (lf 14295802005) (lf 14295802005)) (node (lf 139105067180221) (lf 8781541973183208931348) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822190145161560200) (lf 963877534184423468) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 6715371534432717832222) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1044909887320375304) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 891797393312727066) (lf 3424537) (lf 3424537))) (node (node (lf 7010483411371519295630) (lf 981897979403911246) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 963883583378350274) (lf 7896134297435675148328) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16040911047) (lf 1071933684510507020) (lf 16040911047) (lf 16040911047)) (node (lf 3539273) (lf 111056177938470) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9887652990688889487364) (lf 810737552788455440) (lf 1071984262045827154) (lf 9887652990688889487364)) (node (lf 104465417232526) (lf 7895909108658213191704) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439694991) (lf 725160913262510092) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980287669) (lf 8560199055398266290190) (lf 16980287669) (lf 16980287669))) (node (node (lf 810733705035423890) (lf 774708756708950046) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655861) (lf 6862963500321660567580) (lf 3825655861) (lf 3825655861)) (node (lf 118761685827734) (lf 639585916427550728) (lf 118761685827734) (lf 118761685827734)) (node (lf 1056895) (lf 82468875304982) (lf 1056895) (lf 1056895))) (node (node (lf 102815008792731) (lf 1116988376039227438) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 7379517371482252951582) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 1071931485487513608) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 1125984577426210842) (lf 3490079) (lf 3490079))) (node (node (lf 29140078338053) (lf 1135024764781297750) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614601) (lf 8043618180232095678508) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 1062926485121810444) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359063) (lf 909834881834975282) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4630814725) (lf 3342701) (lf 137447141425202) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 7822104113566684741648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14698537163) (lf 9298086854736732602422) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574767) (lf 675618014934253582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95668115996815) (lf 878297595049787416) (lf 95668115996815) (lf 95668115996815)) (node (lf 16174686383) (lf 7600842268271616311320) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 88521021210650) (lf 14027448521) (lf 14027448521)) (node (lf 16712016057) (lf 8559964871516177481748) (lf 16712016057) (lf 16712016057))) (node (node (lf 118208171548823) (lf 1134996726899245086) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 675614713446580232) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 891795195094941718) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 981884785264377910) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 8043735266125826129950) (lf 1564861) (lf 1564861)) (node (lf 1056863) (lf 8559955859918876213260) (lf 1056863) (lf 1056863)) (node (lf 3506479) (lf 1071965570347876388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 1044942873609175108) (lf 40134926016521)) (node (lf 1417261) (lf 7379409277394614468624) (lf 1417261) (lf 1417261)) (node (lf 15906611341) (lf 9298086864632337252424) (lf 15906611341) (lf 15906611341)) (node (lf 1080995317645164718) (lf 78073244712974) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 114908697059465) (lf 878288799225069596) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 9298113859841822457880) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 909834887673495620) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052860663316666) (lf 882786895388885012) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 84122774184073) (lf 1134999476013858856) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 8855392004271011168284) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961242) (lf 1125974681820889096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490065) (lf 909811792090529818) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798358) (lf 954873083104755784) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178125716103172) (lf 7379517376979811090472) (lf 178125716103172) (lf 178125716103172)) (node (lf 1810649) (lf 1044912086343516172) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 108856349179942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 1044943973120802886) (lf 5033271307)) (node (lf 1433647) (lf 7896107262643771342864) (lf 1433647) (lf 1433647)) (node (lf 61029271330831) (lf 9372081013107238862932) (lf 61029271330831) (lf 61029271330831)) (node (lf 9445818464107209818288) (lf 78073244827662) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190509573) (lf 963859940924637212) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633258007) (lf 9297870667660967264284) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 137449758998646) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243729007) (lf 1044916484390404116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 32437539397643) (lf 1135001675037114412) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091053) (lf 7822176178857304195102) (lf 16980091053) (lf 16980091053)) (node (lf 1810651) (lf 882780299258789896) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 84670314594330) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627843072142) (lf 1135020368882270286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 7896161319033439420456) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 8560172032700990390284) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293515) (lf 129749620506662) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11611021453) (lf 927831143100301328) (lf 130849803452498) (lf 11611021453)) (node (lf 1071961176731410574) (lf 6420178589958019465240) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 1157532865769537548) (lf 131405532684431) (lf 131405532684431)) (node (lf 16644735156) (lf 1044913185855520782) (lf 16644735156) (lf 16644735156))) (node (node (lf 954862087519273109) (lf 810737553727979550) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825639449) (lf 7600842270470639566876) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 8559928836122088685576) (lf 5973401685) (lf 5973401685)) (node (lf 2105599) (lf 891795194289373206) (lf 2105599) (lf 2105599))) (node (node (lf 120409073885339) (lf 837768497676632116) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 7379535385880762466334) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 1044909888260341768) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 127550328455204) (lf 3227941) (lf 3227941))) (node (node (lf 1315079681447600132) (lf 1117012565295038554) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107132035269) (lf 7600959373956556062766) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465768) (lf 8781695091172493295628) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539291) (lf 1071964470836232242) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p34233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208c3e646278c4e1f32411c837104547461068711800a1c443c751cf802e07ea8e2c0332389189e41b88230c4d473606981c5025d472e01884e523930f443e5c0050f96212438451c7838a029a410c84910414716872820ca387136c1e846a78d4e30da8e0c3e5077d42e685c823aa37f02240458b70a18b06cc0148733812a001486287328faf079406d830302791d7609e83ed0fae1d728dec03d051e01d48be51bb8dfa0a542ef864ea3730a8c06451b78b121bd28dac58f09e146ce0a580fa882312bc15580ca881f103c2e28410a36312942af85ca8c9b1bf432651af83de047c0ef51ad895a03220d7c1ed035d46ae1a686cca3531dbc3a951a78b2e0e2c37a519f82420c348cf51a58b6a16e422351a38a2a163424f85caa2eb17d42fb80529ec316cc8ba81c28fff05a435682af1ec11de60f2833f02c6067229fc1bf0a7e1ffc3bc51a18a0a041c09c50ed8df2155c367416d800a43b40b6473d8b661cf409c519f8a32054a8cec791041545868b083c084430c14110519b8ba617fa3a0c7410faf1efc3eb516f81b615648b7519990661cfe406873ea32f0a5c24d80b0a32b156c8bb8c390d9d464e25d8678a323079c1838511027245ec34d51898ab60d34367819d187321543b5c80d0ed52d3e1fa8054964b30e45a78b2502d22b8261cd189171a057461c518f878a112a390c7210ef1463687e864ea3170fd4029518982c6056c5d75153869a156c36591530d2d45be0f3916ea30f0a4c8be47b7873a04ec3db8757907e1d5a8c2c1230015460e068800aa3031edc1ce517f8d36450e8a1839ca2fb079c09e80b50fe71d5c41f873a8e3f1c7c3f947ad8e421eb23d4c85b0f5145ee421875b901a1d6a8bcc28b0c9d45de1a681a0a2eb1dbc40151738b661cf63ab883f100d1c7638e873c8fff1c843ff517190521dbe42d876ea29b45343f8516f827a1d940d047a78f4e0b1a8b6c0f50cf145ae2d9869b0e36201a8a7d14f077d45a61e1914fa29e07f28b3c7210e811d9e0f28766a2cb0b5c87f5163877e45868a781fa8ecb1d944278754905f1c74417515f90821f4e41887d28f271c843c9515d81a6002a8adc3c122b31f043e45157852e126c3275155869a156c34d86cf22a720ec426c84f10994546877820aa29f1e0c3e2c8010f891e9e3d3914d907e21428a5c7210eb945261e984f0a1c7175c1ee4723908e1c8a3c8c79121c60f3a8a3c6ff0b26172a8a2c2a1044d2bee8a28341067a2bea8a2caf706962c8a8a1c71b0f6d0f761db83dca25f12948975141979206820bdc17b001544fe2d986e910b2200a076c35903da03b40be81aa98ff07b42b08c7ea27b0e0489dc29b04ed44e60f6835306f20eca89bc38105d544d61d683a104ed44ce045808914fd44c61a78330a25f0f142064c7f8b0e172a331c7050956198a63ecc7d18fe0eca2ddc5bb0b7a0eca896c3c50ac6110a2f9c5f30ba144ae382866297ff034407b4a9f950e021c54f47b58f6a0e725c7c6470c492dbe5c7808b01122dba5c7cb8f010e2ffa1e3c3b5078d1ece3d9839c9d7b0b6c75e483d8e42203a38dc71b10792f262d98765109e20125dacbc906ea2ed2889d11303350b0e1b282c2a25307b42b5808103591fbe42787ee90171c7c40585b2a24f3e842708faca24b16dc2425121846605b23d9c7b310b3216c42c4faf883e15323a4c8490e913e9e7d785371f4d0b0e19d82f7055e0e7489082c28f4b213c3d25123873a44863d2884f0f69447e29086a28ebf20dc3af511d8542446e1ab82548ecf06841648767107e1e9a88cc35705420eca0a8c1ef02a1445e25283c50829445622c83cca2271dac1ce871f0f7544461bc8330a21f0edc005510d876a002a0aac1ef0a460552885c1ef02a9075e0f5837d03ad1cc639888490fb544262eb85d0a2070d3488151078f16441641b87328e1b1ccc386878b04111ba637b86e8a2071be42ad839d03421ed4880c84f0ec943fe37e864d21fb0e7441788310f711fde42d87f6a1f720a43f1c85b0fc520664238818a17342e485f4719a1821e5a2d3c7a50f4e1c6438d87b50ece0e742d381a0a1f31e343a6c8250e991f3e40087cea1ef431c20e470b8e16001287ac06b083a43ce85c823ca1e3018c134823ca1df1dec3c350eda18a1d7a875c1b102e51e763e8823d0e2f1c5c3ce50e98f361c4e00287118e261c42873d0af079943963c883d121c71c5c3e850e190921cc286fc7cf10021e3a3eec8370fb9437600f81fea1b7007c3ccc79903f61c343bf47858e2e1e1286cc24921af07fc86ac77b0f29428600290a103fd1d0e4238742a1a7016c0c88170a1a300cc10550cf84d608e2866c0cf001503960158271041900560c8801501c91dee423877aa19703b40054729908e1ca23d0c8250f41432620d90c7800a1f74862c8370e15430e05b80a2a1831e2410450bf80d6106a85ec01f03f542ee3ef841ca1731e6c3efc8010fbd42de034841ca16b115c859c41d21630f44857d0990fb542b620d90ab87861f643e0c8470f8142a600e83c2a14f00bc171820aa14b07f4851c00521431dec4238706a13f006c034824f213b064403c509b841a424411e509990921f2a84bc8370f314256135908d21270834848c7970f1321243c4508f88ae0f42846c06704d608f2845c0330419422624b82950bbe1932843c3d30815) (ReplayFast.packedGroup 6 0x41c5384ac7958e2dac0b18b68a57305fc19852b78d76060435e52b5816e0142959c34d0ab6067c3b588550d954ac64178840a55f19348cc80b2a55b1394171919ca5572d845eb808914994aa661b815b16994a9e054918aa54b09248b152a38e820fb2950c01f077d42e603590b8a53f018c049529d842e082a94dc1a301a203f294cc1b104be029a94bc01f21d1483e9078094971b1aa45c65295807a45f265ec26d199d32de65b866719794a4e34186e4a523469c3dd4cbd8cde32f2947c2dd238943ce03590f324f5481610b8208a2c7007c8b14ccf80d6481265bcccf0cd232da902d20508314a3693a864aa51706cc04a5289842e48ba943c27100560822942c0610e254a0e49d89410c3e249a940c97b0c3a25d286dd0db047549fe42687baa4fb44bc8cc9156a17742ec3cd527b80d61062055c059015549e6388820aa4ef1c9c3e85275905e2182939c05d047149c61f283bf24df45641e6526d90aa1b3a935c6390de9201618786a2872b07a440288030e3a1d5c0598395027949a60d481ad06b203ea933c56706a606b2932c29f0cbd498e1c381dca4c3132c92fc3f1078d49763e583cca4b70f7c30052598702495e18682eca4ab0a74066525388ae1062928c5930905493e365924d909a1ed2925c529031e062a924c37d0661491e2e985d0a48b0cc4361524383b6029a920c35705320eca3eac7d5073948fe2eb83d8a47b119487d864ca47743a411c5239894e44aa91bc7c1078548d6152865ea4671c6c34d5231841e0b44105522f805e082a905c4e3241548b625083d8a37b00948de47b38f661b9a915c63f24530aac05151ed803a42a68f690a8a40b48143f052278d2a19e2912c70b242a1f748a95223a14607ea910c6c10d7a0e1488f42f393360bc617983a105e113761f184dd079d114622887ba8a7f15dc29f521fa3da0f0a8a9c3df22a5487616e8d20a437095c47b52198172020a90bc2cb0cfd48568f683bea427129c32f52118942197a907c7350f35483620283c6a4170b8c01781168e5f1cbc3e35209853a09e2903c2e3005e0832902c7170471480e1fa83c6a4030c1c3de51ff87de0f628c4c215231147f61368238a3f71ddc1ce51f98e36217a8fbc269005608321e7c033079d47d61e385130ac6172a8f9c7af0f6947c609f8054a3df007c0088d42a3db1f0400251eb849207fa8f4c2690471479e1f483cea3cb46e48dd50b1805a11648588418a3c71d3438751e1827e013a010c0210e2546f60078714a3730cb48dc51bb8d861b0437686d5076546e619783b2a36f149407d51ab9076469e42686ca815702ac03b51a180620f3a8cac4df09c63bd28a9d15307b142a625f90a8a32308748c4c01103f545e61459180a2ef1b4c360516f876a17428aac80b10c5454e2268418a2831c2484c83cea26700b4899513781a2068c0c5513388b20f4288cc64b222720bc402475d8a1e1d7229fc1e30a7d440e0f29140953f0794889485b893246f2427c6f922a521260f291948ecf0d143b348478df2455241fc30b226d169e0f285a6906f142c8b746ff8dfe469a418c1e5231120968998a9e9037079488147d78a161f5a409c6fb232120460f391a0901b1be48d548018dfa45e23f3c1e522ed1efe18891188d371bec34d46998df61a620cfc1e5033d06760f2819c833707940cd41a183ca0682372c6f70dc91b9e37b86e68dc71bdc37140af83d202ba34bc6fb0d2d1b2637c86c8816b07a405a40b183d202c2324c6fd0c91193e37e864e827b079c09e413783ce04da09cc1e7027104d60f381348277079c09d46cb8df21b2a367c6f90d9d1b1e37c86c68d9b1be4366464b8dfa192a3b6c7bf0ed91f5640687e68f6320343ea4777901a1dda38ac7b10e291d463d887508e8f1ec43a3472f8f621cba393c7b10e4d1d3e400874e8e5b2004396472590021c923f2c8310fc91fe641f87f88fe320fc3f847ab907e1eaa3fec84f0ff91ebe42787ae8ff7216c3fd4761904a1d823a2c8250e89203e41b881a8e5720dc39548099092204a403c847102116ce40785b2900b20242d94803900e16ca3ddc8050b651ee640185b2873b1eec1ce47078f720e72002c70700091c5638a80048e131c2400241bf83c606fa0e0c1e3038102ce0f480b28387078c0e151af892e46ea8d6c591235d447e37f91b68e071c0c88f519f83e246e28cbc1f1235943b61a390eca2af07a48cb47798aaa1de2897c6fd22ad44b628d912ea1130c448a24705894a44b2066c1f10199031e0f880c6819707c406541ab83da06aa064c1f1019106a60f681a8834f07b40d341ad83da06b20efc1eb03bd076e0f581da8cc31c14330465f8e0a197a32ec7050cb91c0637e908887b70edc1ed43d7876e0f5a1ecc3b707b110861dc842082af07bc0ab415383de054a37ac6ff0de91a8e38186a283b307ac0ec41dd83d60772379c6ff0de51bc637f86f08db71c0436d441183e21042894c1ef233d03b62b080ec907b0d7489447bd873a16cc41e87bca3bf0e743df87bca3bb0714050501f8bae11fc1ee448d800207ea243c487091a40ac3379080891b19ac336901c890f199c3348665203d0a0624685b9090d09ee13d83a30501431603090c4a33b00cc8ce50b3805a42ca387c70f0009476e10b81f8a3b3456c1e651d7803e0f0239ac8010e69475600f83c2a3a7)) (q (ReplayFast.packedGroup 6 0x1b0c24c857f0db61b9c9b6915482bf2d2c0ad81eb169a2dd454681f1148a0784634833f23021d5c1ce873f26fe477c3fa885702be4e2433b8b9f0ab24e2a5a6c1e11696056c634833f23021d5c54680d9169a04f29c5c0db027a132401b803924294e265a5833f02b61a9c0f5936d270f1b2c5d653838b920ec42fc912aa6ff00f424c92ed827a45fe0c880b498d307ac37e86fb17524dac5d54b4d83d62d2c0ad891703e2291448c8a8d0b920ec401e8b95169a1bf42f68ba8969b2d2c0f5815b151a07c4522803d172a00d406c891712320cfc2e381e10b92477c1ce87f50ed62d345cf83c50be610525a6c5c90b8615640d0806d08960eec2644b4b951a0ebc0f881eb03c207b41d881ef15b228c41b4917f169a2d2c3398671161203fc59e833b05fe03742858c6926f22bbc9b58b49052e46043ab813d006a00f49768b2ca6f300ec149932902792d2e0f681eb15b20da454685c907622d2c183851126f244ac5a4937f067a4e0c57c538580da02d29c1c3ab0762095a9bfc1ed03e228c414b8511060e1bec0f091df108a1a6c2ee81ed15de4dee1d783b104514de60f68b4b0df60eac0f58ad906d207c451888e511c607842e483b10bb2491c34d865f108a2d2414b91df067a095c57c52358b7a0e949ab517f83d607b456c836903e228c454685c90d8a0d049bc8b4b060e14449bd86bf26fe17648bf828f05120a5c57c8b05169218c491a517f8a220c1c37c81e122fd4dfe36283070a224dec35f86f903da07c451885bd03c217241d883a522562d2414b849b23be4dfc87f93818c361bd29bfc6c50d7e07b41d885c922562d242ed8b2d10ae1a9c36585c70b7a07b42e485c3074a155c59e83c50dea1104205847308414dee37c81ed03e228c40f58ad90d4e16f40f085c907620e9466c86f1164a160c9bd85d922562d2414b86470f654dee0f686f903e228c40f0937b16920a5c8bf537b83d607b456c85830b920ec432f861b0dce48cc42f53798d8a2a342e383af26f21afc9bd86a2a6fb19d459e537b8d4e07b40f88a31266631d401e803b165a17ec577533383e207bc99985fb009d4de636285bd074a1b0437853778f520b9a353c5bd074a1a9437886a6a6eb07c40f58a3d052e2e1a590c1eb03da2e240ae8b20964707ac0f68b2294e707ac0f681ef14e605745415373a2ae064409c5371a3be211434b536f9696056c5d5536d82b6156c5d64a8d83d607b40f78a8d02b629e29b5c5c9076217dc89546a783d607b43538b24a6d302cc9b3c71d0e0d1a9e2e183ab0d4a1b6c9b293630d4d47ee08282fb23f6070a9b2c1eb03da1ac435592baa6c707ac0f686a916472c8c5c540eb81d6054a9b0d34d00661f441e651778abe45da9afc24703f547a603191e8a6bb173c2e6800aa6b709b431253598ac206b29abd2470de94d5602a80caa6a70a8c066535180c21c52268c4cb09a20eca871d0e325d648fa9a7c0670e294d3601987148e63116c1388730a6970f6c24f83dca1af435c11d534986ae0b3a9a3c001036604429a2d20f04794d0e24e8420a68301ac90f533f8da21b0299ec3eb043a46442f388090ef918ae31584a10cc14bbe00992eea6771f8420e5339897603f299bc5970de11d163a28780a66b093c8e7533383e207bc028533183e207ac651c47501411996651866519414cbe87781faa65b0f9c10a9162a65706740df876f0ec54ca63ab9180a64f160c1bb81c0a64b0d3436553238f821dec1e080dd03f94c861f392aca63f15742c2854c84b70ff41ec425984b20ea412d531d80aa013c28a84ad07654c6e14b849b0c994c661db83b90c5e12842415317870e165c31886f4a62b0c1c288813b09f71fcc05944f789f616dc27b5313810e0dcc0e15311876e0ee424f8484a61f0c2c14d822ea61b0c1c34b530b8b2e077a984c51b0a260f6a979d2f30cc212bc02947478e8e1f1a981d303260f4c1c22d845d20054c1e809845920154c161c5859703b94c0e72e8e5308ae3952980c5890d721bc2935c38924d54bfe31d864325fb0a7c89552fb87b20f74975c58525d5498e2c89262a5f315ac0d752f787d60efa97ac43d08294bce2558660a5e3401c1f38ffa8893127424444458892170422247278e4e1f1a977c3e7077d49ae2c9926aa5db17ec11852eb8a2a468a1f8c42907e20eca974c59103bd1cc620e873101294b9e2ca85970c854b961508351066d4b8e0318714a5c307c40f7804ea5bf186425386608ea3045c1e887510fa14b762c683b2a5b70df42c5818103b54b663c4909900660f3c345820aa2c3007c8b0527985b649e296bc63b013618f296ac5170d45493e28984f48b5b168c2d585ad0d560dac92752d386ca0bdc3da52d18ab6213488086cd0652067a967c3010d2d4b362c783850de14b2e292831b02ad4b2628a852302554b1e29281528bdb44ac2f685d08ecb1d9409c52c58802180a961c5cf0bfd4b062e986510bfa19cc30c52418ca2174c8fa83890c7547d62e986510c7d32de65b9240a3cb32dc8f251bb996e46ea8dcccb723e946c665b91b8a34732dc8d85139996e468a63fccb718fd1efe65b87be8b9732dc89c43b3996e172a19bccb707650cd619a839f066d4afe0a392b4a57b00b41e652bba5522eb2591c15d16452dae23a842096d30ddc3734acd8b060ddc3de4a7795ae041453b4a71959a) (ReplayFast.packedGroup 6 0x7ac0b18a25036a2b6c24d82970dfa22fc0f78a6f117a1a9c0f085ed15be154c1a086cb10aa202c285851115aa2b7433a938d15962c9417f85ac8bdb170c1d586db17561b0a12ec15f03da07ac2de83a50aea2c9437a810302be05a40b181eb03da15d4592857315a618d40dec8bf117a17420dac10303d6057c0b4816303da22fc45e81bc820707c40f585c90762040c4838a3d120a06d424d8499170e17b45bf41b583d6040c0af8a7303da2b3c0da8b210a222bf42aa81e104ba2c942ba880b108609ce341930c84bb16f41d286f515fa057c53981b5164214440f581ed02062b3c2aa81e104e6202c42183070b920ec412e912b169b176434d425d83d6040c57e815f14e606d4590851103da2b3c2aa81e104e616cc8a59167060e24140f88a3d120e171c2e4937504ba4dfc3cf8b7f006a4424209479fa296459c976427382be07ac0818905120e15cc5c08bab0c6a174212ec10303d624144839246836b2bf40f58103120a241c0af81ed0f3e09cc0da857504b92bf60f58103120a241c0f685c907621bf437b8b87164a48d4895427383d6040c48281ed120e057c53985c7075e142c2878b8316fe4e345928afd0d4609cc9ba81eb170e1e7c0f88a3d07620e942ec85fb16b200ec05a873f1066193430d861f04f22db257ec5c90b8601b48c742738b920ec4139479f83d607c451e85c90762126c24c8b8716fe09ce2fa912a836b057c0f581ed02062b3c2aa81f1147a29cc0f085c90762202c3dd85b310aa1fbc8b3914b036a2e1c895936b0bea2d645bf829306064dfa0dac15f03d607b40818acf02c215540f88a3d14e61a9c14b81eb03e228f40f68acf264a2e2c338867317062dcc17f937f2715040e1d585c3020606d436186da836b06d40f881ed02be05745148273163e126c0f58103164a1bdc2bb8a730d4e078459186bf0aa6336466e864719ae1e7c59083070a2245aa468c8430d351e7e0f881ed14524ccc63a803d00762c642fd8ae4836b07c40f6815f02ba28a41398b1f093607ac0818b250dee06d42bb8a730d4e07841d585c30c361b9c43186c30db62c8c2a9880b0a222c8442e884d10c607840f685530d96202c1a3850b160e19d458d427383da057c0ae88d1119e06f62e483b116d1040e0f6815f02ba234446785c90762040c5b48b1e820706d40f6815f02ba234446785c70b7a0ebc1d28b4d1756040c9c48b208207186c0f881ed02ba28a457e808709360a5c37e81670aee29cc0f08511037a202c3dc85b30f3e20cc3b7916704e6193498980b30bba0414081922f00721c420dec1f103d614ac0de8635014a321a5d5c5bd074a1bd25a6c15f0b7a0e9437a815d0c6e06f60f688d1119e17420dac1f103da057c0ae8a2911a2233c53981eb071a0ddc0dc81b506e62c9457e8b4d271a2c7c590849b262a00ec8aa8ae482bf057c4d989b10b920ec40de8c3316d3197c923912a8b57160c5b4459da3561a6a0dec1ef02be2aa42ce8c350a220c1c2d581ed163a07c452c81eb170a07841d583b1052e126c0de81b70692095c5fb41bd936226cc0f78aa903e229640f58b8503da0ddc0dc81b506e60dbc592931517fa306491a803500764c3c5e541b7836e126c14b87bd073a06540cc873f0eb6455c0d98138836f0a5c0de81bb036e0e7439f875b26e516762d5815f136226cc0f78aa903da07c452c81eb170a1a9c8bf859d06060bfc5e58c1726d64e346198b250936160c0f78aa903da2c740f58b8503c219d43398c312552156428592908b57057c4d889b303d607b42e483b10dfa1bdc6198b250cbe18a42e8459d82be4da48bf859d03de2aa40f68b1d03e229640f58b850d4e07841ce87b50eb621345d58bcb00761f5c2d58c309757057c9b4917f0b3a07c452c86a726d62eac24d8c32a6d326c44d981eb170a07b41bb825ca2ff07b40af8b1d03d62e141a2834d182e19cc9544bab83de2aa40f68b1d03d62e140f0839d0f6a1d6c42685ab1862156428580db0f7a06dc09c4b4b8eb61cfc287937e8b5719c4954855b0d9516760f88a5905260a5c5e5936b1865057e35381f103d607845468b4b02b60cfc522815f0b56168c285850f0a222e7c5ca8bab0b3a319c66f91df05260a5c5b193831751337e0f582ff0cea2dd2633c1eb10ae19c49c3459d83d6245c48c81ed06d609769c68b2482bf07ac5a5815b122e07c45228919067e2a3435381ed02be2d8c01d8293060616745928c671752126c9c68bab0bba097405a92330e7509760f581ed07560ec4036807504ba2b1a634c303052600ec1ce93790e7e45fa633c1f103d629140f085c90762197c3178b4d173202945b88495237e0d9c63393688b3b2a3418181f103d6056c522829300760cfc0f085c907621bdc1b5937923be0e740c888650e7e02d42ce849b0dce2ea430d865e82bf07ac5a5815b151a1a9c634815f060e0bfc5d58b7526d62ea4370c1eb03da056c48c8917271a2c940f88a4509360cfc2e383af03c219cc351936d175a1afc2ec8cdf0d96214c42a882f10161b8498d538d8b8e16f41d783a527134d5c351415f9696056c0f58917123207b40af836b22aa2c929bdc3b1074a09e28aad23526f52d362e483b10c62197a0afcb4b02b631a40f881eb148a1a9c0f081ed075617242e183b102be0a2414b8b711752197c9c1861b0c6618c45ca8b99164a))) (q (q (ReplayFast.packedGroup 6 0x7b40f58ad903e228c40448b37010e2c140c48199164a065c0c98b1d0206181430d86330b564a3453041b7909a1b220ccc1ed03d6057c56c81f11462066459b81b7010e2c1431c937a836f057c0f68199166e2bf40ca8557167a07ac2cc8b1d06821be40c98ad906d207bc53c81f11462238c47281e1271a2b241838707073a1c743bb80b3038600d401e8107165a2d0c1e9912c833307b40af8afd032a155c59e81eb0b322c741a086f903262b641b481ef14f207c451888e311ca0784044938d15920c1c383871d0fca02cc0588035007a01b45968705225a105c1e48460832b2bf40ca81978d4a16f41d281eb03da062457e815f163a1aac3788b24832b07b40af8b1d06821be40c981eb15b20da40f78a7911c623940c481030c0a0784366885510ae477c18382ff15922c249c68b250b06202c285937c832707b40af8b1d03d62b641b481ef14f207c451888e311ca0624081860503c20ec42d785a5093612545308b370c2a184457e8afb03261b3442b91df06060c1c5778ac90bee2e020c9c1890b7a07ac0f683a50d4a1aac592862f0de5057e0c48193032a065c191815e832f07ac0c4819302b6040c37e86f914c218445d6419583e207ac0c4819302b6291414b8a6105122dc448b89190d4e17420afc1eb0312064c0ad891712320cfc54681e103da057c2d1850b0a222e7c564938d19be2c948ef8c670ce24d920afc1eb0312064c0ad891712322a340f6815f060e0bfc5648b75271a2c9433986bf26ca1b7c3708a6082bf07c40f581890326056c522833f151a040c30285c703c2172438391df0f6a0e7441788570eb62d2c5ca819718d206640af87bd26da06542ac813d173e184401a83c514c210542ec8b4882bf06240c9815b03d62d8c5ca81f1148a0cfc08186050b920ec42cc81b70c9629842fc866107aa2bf4366815f0c5e18c48df8b9887ab184408141b7810a07ac0c4819302b6245c48c85bd0b92186c22f8b9909160f542e8419983c2064c19f87b5032e477c42b8707105e1c740f881eb0312056c52281030c0a16f40f683a5033202c42cc8075158e185c30a8afd14c21b3434186a502be186c379419783e207ac0c4819302b6291419f81030c0a07b424d8a610c22185457e8ac700ea4b420c9c189020607c40f581e103da0ec40f789b313622e145548a590326065c2f98ac90df6144499f85c3164a0ddc0db8c3316d217645b98c2f170318ac2e84b7383c206240f58b8503e229640f78aa90be62b2437d8511032e064c0f68103267e170c5928377036e30cc2c18605092a02240cc828f17ee184c57e855b101649b20ccc7070f7a1c740cc80b096db156c3674b698df61814423869b186e211430991df051e2fda2f9c18926d2065c0c981f114b207bc55481eb170a040c30281e103da4cfc2e18b250dee17cc6198297036e477c2d1850b10ae30c43678671186d17ce0f581ed0312040c99f85c316da2c920cbc19303e229640f78aa903d62e144d889b30312040c30281e103da0e5c18382ff1592305c9c68b250b0619cc33a8afd1862156c28580db0d9e212442a807510162fdc24d86151865064e0c4810307220e4c1a48197068a064c1a68bf7182e30dc3098c330be607c452c849b03de2aa48be850b0a2230c433a8ac88be707c452c81ef155226c44d983af076200d401d803d179630b4118c5f304612d2614b849b23192c1e2a986c6958b18449b140ff8936444c89740ad83d607b40c48103267e2b14565815d0b862c942ba86f703e228f42aa8a7303c207bc338867301fe2e0c5b9850b01b60bfc0564acb83122b145398103267e18140f881eb03c207b40f78a29159e170c2bb8b250dee2b2c338867301fe2c6c58385510a160bfc06e80ad992a14ec29c8c93098a10cc3fa87ef18ee452c3dd80ad02792b2e0f581ed159e0ddc2bb81f1145229cc2e383af03de2c8c9b185530d8e212c4298859105e1b9c30d86a30bb244bc58f85f70bea2da45724ac582064cfc0c486050b8e0ebc0f881eb03da07bc0b18169144a29bc2e18b250d6215d41b58acb15be0d04364884b10a6216441786e70c361a8c2ec912f15b617dc2fa8b6915892b2e0f581ef03da29bc338867301fe2b5456580dd192929860f581ed1692056c5d446df83d607b40c485bd074a1bc459285c7075e1a8c546810303e207bc32885f70bea015c5c086df007601045304b8183d607b4577815b16c52db62e383af0d4607c452c81ef1552040c32885f70bea2f2c5b4c05700761b7e63a8c730dbe31c2564c189159230d257ec18903d607b495d4ac983d607b49b746658ba645ba0c4c103267e07ac0f681890cc91b6e32885d30c791a9e1d883a50c5a09e2341c2970c9518de14b849b223117b628892008b8716f41d286f08b5b43a493941b586064de2081c1eb03da062408181b484bb09a466741b5994219a464f416b88b632f20afc15f0d5a1aac5d7415f971a2e12081c1eb03da0eac2e186a702be040c0b4816304ba16b430d816b164a1b0c1b586db0dce2b7c42e85530682469a0b5c15f020605a40b185ad03da07ac0da8adb02d617b40f681eb037917b60f681f103d6289424d829703de29bc2e383af0ba6175c31b86350d462b240528ad315ba022c6468c851912320c2ed85dd00664b64956870900724c522d6c25d03da057c081816903e2) (ReplayFast.packedGroup 6 0x3220f5c3e5254106f61d183ad05d506ee24d80b123321a0a0ccc8230f15065e28685db0d31064e14c827683130cec17b870682cf18843264165875a0ea4167415f86ea14140848693040204ec17487a90ea5040e3269233105902b61838698806f07ac0f6818902ce2c940af803702d2058c08180ad0ae62b4c0de85bd074a18d437a41038d4a170a056c189006e0c8c0f581ed0312059c59280ad02be00dc0b181ef02d229bc28881f1144a1bec08186050b7a0e940c98835032e2b1c19e828f02ca16942a98adf0c222b6c9c0864a82cb215c30281eb03c207b42d986cd02ca2b7a0cbc1ed03e207ac51281e1032e16cc24d861515b5065e0f581ed032d064e056818902be00dc0b181eb03de07b40b48a6f060e07c451286fb020607840ca8ac70326065e2a9861715bd064e0c481ed03d6057c01b816903c202b437d816303e228940f78a6f060e06545638167164a144408186050b7a0e940c98adf0c262b6c9c08636832b0cf414791de832702b40c4815f006e058c0f581ef03da05a4537830703e2289437d810303c20d048ef82970325059e056818902be00dc0b181eb03de07b40b48a6f060e14440f88a250df6040c30281e10d6215d41b5816715be154c1a086cd10aa215c40591df0936064e1478adb0c2a2b1a0b3c03706d6057c2ba86b1015a06240b181eb03de07b40b48a6f060e07c451286fb020618142e381e10b92059c2a88ad50c22185c56d8ac7052e0cf45a491df0bb2176c4328ad10dce1b941e2861d0d0e102c56983d315ad059e081818902be00dc0b1816902ca0dac2ba86b1015a07ac0f781ed14de144437d81e10f722164949416583da07c40f58a250936184456d4037815a1bec0af8189020618140f881eb03c207b45398511060e4cfc0b3815d0aaa28f42e18b250aea00dc01e8499032e064c4058393051e21543678ac70c262c8a01bc15f0312059c0ae81eb16fe07b4081933f120a241c2e18b250aea05842aa80ad14e60c1c28886fb0c0a171c2e483b1006e05941dd81930c222c8c42385d908164424330419383d607c451e81e1170e4dd424d819482cb07ac0f6818902064cfc0af816702ba170c59281f1147a15540568a73060e14441d783ab07620e9401c8b83078a330429d9363197e185c2198ac700ea31f201cc0db027a13243f78754806f07ac5bf81f1147a144437d85c70b9200d401d8039006e2d6490a81650376105441d83c50fde2e0c06d84c882cf040c99f818902be29cc0f881eb03da28a45678167032600f401c8037163206642a8852f242a117c58d419982be06240f581ed159e07c45148a7302064cfc2e18b2506ee15dc05683070a221bec0f081990376210c422880b23be126c58f86150c222bea0ddc51104e506660f681f1145206240af8a73032600f458c803b15ca0a5c58f85f90375064e0f581ed0312040c99f85c3164a057c567857703e228a40568a73060e144437d81e1045e08c458f8193051e185457b419383da078453981f1145207ac567857704622c7c1bb8193158a0662118c2970936064a117c18902064cfc0af852f0a56334a0ddc3af076200d411741b78eae04ea0c9c1930b66459c059419983da18140f085a50c2a184457d8b2323be215c366416583d607c451e81e10bb217e40b24197807a12640cac79f0b65059607f8b86815b065c0af818902ca05740f5816317121554081860503da17241d8933f0b8602b45928b230aea4d8c1a686cf109621640ca838d26ea1b9c2fb861b0cc106560b2818902be058c0ae81eb171202b4591834d0aaa040c30286cf10a620bc0cb81f1147a171c1d786a30bb217dc0ca864f170d065e0af818902ca05740f58163171207bc54181f1147a040c0f68b5900764cfc2e180ad164a4d8c9708c74832b126c24c8b870bea2dfa0b2c15f03122b2c0f581ed164205a456e415f82be05940f681f114620a3c57c810303122c7414b861514c1064e0d981bb22e604ea0b2c1eb03da057c56c81ef14f207c45188b1d11c623940c483af076205940c981b3032a0e4419d8b090ce62b242888197046204ea0cbc1ed02be064c04281eb15b207c45188087160a022459b827f163a0624592819903760da43a98859036d06560f581ed0312057c0b28193010a2b640f88a31010e2c140448b3704fe2c9437b81b3163a0da40f78a7903c2065c1ea8ac9032a46043ab813b0a1619c459e43d58a220c1c3db427f87620e9431c827c832f07b40af81f1146207bc0cb8a78846300d401d803d15de08c459641b787620e94373861b04fd06660f6815f03d606240cc8b1c832707b40af8b1d031207ac0c981998d4a170c3578b24832707bc0f6815f14f207c45188193032f00ec577803d165a00d447188e5075e0ec4118419382ca064c0f6815f163a07ac56c836903e228c408181e101661cfc0cb8ac9032a19cc99f8b0918d60cec1ce419783da07c40af8a31032607ac56c81ef14f20ebc1d29315020204141778b12832b07bc0f6815f14f20bfc3398b0882cb064c0f6815f163a06240f58ad902ca07c45188afd032a155c59e819703321afc1ea8461036e02ca230c1ef03da29e40f88a31007a00e401b8b2d242a117e1e28cc0836f065c0f6815f163a2bf41a081030c0a06dc39c43d583d607b40af8ad903e228c41d883a5010a021c582827d02be)) (q (ReplayFast.packedGroup 6 0x454e8a983bea6bf3bbc16d8f50a6a3406c9a2c66920fd4cee00380090ba14256017832505b6425299bc26b23a300bc16d91d0a667019c846802f21d14cbe3378f56a64b19bc78453238cde4c663349056a61f19bc822530d897e14dc856530b8a6e01a48564231897e08c48de87c6a51b085c015928c973f00ac5cf53018cce3caa97dc217185d4bbe033832525db00ac87490f0a5c319bc58452dd8cde4b66334906aa5a70be40ca52d18cd234f28afc69922be0fb2963c38505dd29ce21b8a72a577092411c529380d2493c94952a98cd2393a3fac6691d211db63b687f4a5271e6c8aa528d8e224a1a912c06924494a1623e846d076549e6334907ca4df01ac912526d856a435a927c7c50fbe454c950523b992619a477152358746095a919c269240948be33790029b1b016c6c652238cce3f227a2c6671e89480633390148e5f00740c8872f078547ee3889204973f1c4c5cf51eb81ae03528e1c02f243d46ee33791ba8c1b1f0495088190ef618328c6d18d1ead46fe3338e5ea377199c7af51ab8cce40328d3ca590a8a1d42864c02f2191463e3338edc990b00bc10b826b19093b663338ed8a31b034476051818ec205ca8bfc3252119296652c8420a2e709dc31f516b870209da8a5c4752662452a8b3c2db01c945561248b80a2974bec21051139e0e033c75f47bd80d21ef25c1d113170544b62a686c2971301a422c8b892675446678580cf1d85444e06880cf1dd5439e1be81daa1c7199c78e50c9842e488a862cf0701a63d52859c459216506663238198a17b199c81a50b181a63c627adcf19019e3b3215bc325056d3c4679680cf1dbd3bb67b780d11dbd2e060338b809d4f02b48bd813a9d4b3b6c0678f269cf30f945544e698fe2131272cc0310f962aa266fd0e7083133763f092528e8f1d1c1e14cd98e5a1e0a66bc05f243d30d60d98c3499a73c340678ec48e5f1cbc03c4cc1802e017412390a0997f1e6c159823a997b3c340698f589943328406880cf1dd9328674e80d31d4d327e22691c2992b2e3410b87870ef630ba649cec501a23d62646c2170b6532263338de2990f085c642d32f2409320e3378b7e98fb3d6c0698f10959312fc5644c77809e465c02a4c75a296215a380c70118e7087c3c9883498e3016438941f98ef607e2635c01b1d9931a6124901895cb2b9421045e39012178a633c4e505be17ca61bc45d04e2431261ac4e5022d30ce2a58420986320e434b4adba0362b6c80c4c2f80360afc0fe4c2d9eb230663348f70982f0924033832521ad2d2e1f38b4a97fb19a483c4bf7804e48525e5c24921ad2ebe7c48bad8cd23eb25d5cff9175319a481e41eb8f8e07aa5cfc79b23d12e6612491e895b3113456c4b95805a4a1258cc01b16312e3616d9288971743e49054b89805a4d425c3c0b701052e1684c8ad097073a640698ea497030c9411d4b7f8cce408a5bacf5d01a63c4a5b9c66720492dc610b90d096d33c4c0678ec896b319bc6ab4b4ba4de4bba5a4c3e51a712d0e7c582191ef12cf63378b378cce4002596c66f164b199c7c84af9804e2be2591c66f1ca52c8602783df041e458a306c60d0bbe42f24d9c9b30c192c7e3348e68963b396458dc6691d152c6615f91ea9627395c584c6691d092c16333866f1cbd2bf63378e3095f7007c25f82bf22d108be05b822e95f30f9c1e6422fa56a08bc0294af780ce4852577c3e524de07aa0ccc62503324812572c0b70fd6162c0504adf8cce40c256ec29d066d1c9e76c8d6b097e007c10e802302660fac118872700892b3e0178ace95b7191c124860c95b3097c8614ad189c200c41e84acf84d648ea566c6671f411fae05b90c301421ed61c381da897314dc25c87b50fd52b2e25f83e5159300741e0915915512b1e7318ac58cce39a2554c4e123412a36033800482a305440a9852300a529e6041856b035529ce21f83b294c3085c10a8cfe94b311c43a84a3186ae095a0f8c24900ce42820f6c1ed03e2020a48cc35906ae24641d4835906ae032c0414a2980621c4a364c1e30d9128960ff860f1367203c3bf49198952020a472c379066d1d46213875090b70d4c0d5484988424d0c96e4847870a190a41dc3870c8520c61e58e1a904738641928e12901b115c73c47e7853a032a129c25304a20cda3f2c51900a91ef629b841a88e711cc87184208f7309ac90247b787f213b41ed47b580d21c521e7c3e5079d1e7e12f83b087fb0ff41ed475d8a6e01a4864475188620eca370d2eb08411b7e14f82768d9b0f7c90a45ed83ce17b2364c6f715991afe0f391fa8073142c01c40ff8dfa03fa1eac1e707a91abe0f48b488c6f07a431b41b583d206d2353c37905dd1a0e03193448bf300bc93c45f380621d422f4c1e70eb906261b2818882bf0be40af419583d206522e4c01f26450fc619d92d287df0fbc1f845c780ca42c201bc0372375170e287885a8b7b0d3442441bb852e06ea0b3c28b02cd16ce00b935e8157003405545af8df220c2056c5110159169624d86828a5f156c99240eb8a3e03aa116c4d7078d08ae11683ad045514ae288930c88c31614927445f849a49ca1d8c03304110ebe2ad880c8757156c3f343a58b264c6212dc5d504b50e4e1c59336871b0e2c985432386364b1a13fc37f260109ce96c85e88463004c1f583c0845f0c5c0a941ef8946) (q (ReplayFast.packedGroup 6 0x172600e8723042a172402253f987020a7c19b53f78d0219e429083150d454fd62898848a7e71574289858507654fc688e860086b719e41ad82cea7df46dc33f53ed80be106a9f5c60327d317f41548226a7cf1a84292812b27cb04a49f1c38305d94f869a1914708414f7e19a833306fa061a9eec11f09e94f6e0d18186a7b3163c36153d78b9e0c4418a8602a7ab26044c183cb130d3f86134826d1fc14f4e4ba89430c0e25e29e8c6671b294f3e3338e9080b301649b253cd8baa17429e5c247173d1afe1b786bea167019485940398ab200e207fc1e901fd18de37e86368d5f1bf4357473180ca1cc29e4c3b90ba142c68588f628b7b1be42de41678926059a3dbc5d50f6d0ff62ea83fca78f02dc02953c5863e06329e1c1a303094f0618f81b103194efe05b901f08fe028486185910f694ef62db854ca7770d4419853b98da21aea9dbc3df25414ed610b8b2ca763428c8c4536b8772002a3a3d36b159508c61188747101d496e16e91f6a3a719442fe4231a4b612fc1188067003a474c911537f88124afa8e9c033243d2e3e188867e879b2e3c8e983cca61719bc9d5525b8cde1d1c9d552379e12033c76050af8da21862565c03321321e241e6925b07611d1e3a38acb003a4e2a565c2310e8e2b2c3a3938b097e001c00485d1046200c427090af0cce19bc80a90230ba640a484792370f912b2e565938aa15f199c337874702024dfc06b84bf01aa08c424393b11865396655490af0f791d1e33786672616199c337823100621d1c3ae90148e8f1d1c333866f0462408c1f28e588e8f199c3378f910cce19bc00380090ba23f2411885d3205213843a38e5980ce39623a3c3e71aba019c61b8e5f0062056408091c9089a2b943a38dd8a7670b8c8fb515b87ca456c73c53b1889a0f0c8ac8ad0846308c49d7c66f23554eb61f2821723394e467ab80d31e114cce0f181e702214306154865ea09f14e48274c858f1e4a1a3a3c247159d182686087088463199c846860904624cec2eb85d51f9240943a38c85003a470e25f91c2990b199c335902b20524e2c642930b803e3e42642d333159e0c7c11f93a88e8f01ac02e901508663762118c6670cd6423430483bb101e019c9d580d7003a12fc99d85d70baa40a47e490252056408c36882312616321415c8747251a3e423a3c01d27221d1c00a50b78a6e42da9d5c667271d4ea6368933f0d7a4b7c9d3c3a3223d4e562568414a5f71944300508da11a4e7c9ca866f2676175497d8c9517f94bee3378baca11b4e7c9ca866f0cd24cec56d85d70baa0c9483f8bfd211a1e543bd92fb1f59496e107925aa72b4cec2eb93a70cde19a49cf9395212a41fa9d3c66f274b19a49c953a186160bb29cdc38b0de93216340867b0ac632129b9c05500a20a9c114536b8c8a18929b2c71101c94b8e368936b267d4a7638891f6a5271b44340526f85ba039208ac02b25c5008e01181330229489626c8680a2d301a40308e749fbb119c238842f0765081e103823c9f8314dc7ee4f6f9e0a19a477e46098c12121a642c51d09b12cb68a881fa8e5f01849464609a67617542eb8609165a007c124872f190a48947e08b9f005e3dbc03391689edf395c80d847504d61084643854b1edd3f06596933b0bae1754397801f049232147e092258492007c3338fc9005e40a41358c8720453216334866f273e41fc64290788e5f2cb4124933b0baa175c00f8adb00ce488c5cf92250e5e405c10b81fb0efe425c9cc901a8e5f4cec9118adb0baa182420b8667271e12fc397902304624e42912c6690cde305c15f939295b7203c9b28cbc901f19bc9d04809849226ca306c0b71a5518265968adb0c12202440785d70baa18347e049b3936607ea8b4cacf219241da306c249202e18343ca87d927324e6a407c8090c12403c56d8b2d003e489403491530f0a1c5c4078249040707ec1018238901f18247e088098c122b6c596801f0cce4054985875d097e4e3c0178fc88c132b6c596801f0cd219bc93785d70baa3f8c835907f20f201a432382170bf24e4c15f8c2f22d21df43bf84bb1012203c304526f8cde19a48358adb25262cb256dcb2d244649bc9d2900f26e6175c2ea8605253a405c3c3881915b54dce596801f26e632f29d2d26f24462cb400f8667274200bc9bf9015274712fc9a053a18cce4e32937d223165a19a433793a124de17549ca8c9520f149be91193a10cde19a4835802f165a007c93753a18cde4d963349364a4474e7c9118fc0a73f19a49cec66f1fc54e6e80987bd20354e66135824900ce08e28a9c7c70fc2454a94eccbd005e407480b82e325394d7e16f935ea6cb4d94799539785b60b7c7f153959ee2034477153939e66033c771474d80c200a40d9874d0e1d2e7e0318b9ea303018401481b323021c3a9c8c4871e2a405465d8dd91cbe35748d383fb257d4e3e76580cf1e294e367af80d31e294e2e33793898cce4dfe9bf8f5ea70f199c814474d8e9a045a69fc3271a7d2cb65968baea7071ba4998c1c30e431c8443246e1a66211d437053819c4a3d7c17180e4a6ff0344765537d8cde48029bdc6691af14de633f867b0da613629bad2d9201d4dce017926ea6df40843349082a6db11fc12d515380d2454a9b5c6bb26d30dfc37a52278ad2112a304c6090bca1b14913536581a63dc29b1c31525a9) (ReplayFast.packedGroup 6 0x226e13483b0912b01ac863927a912309ac22b8cce89a7133c07c44cd899a134c1d948698ada06ba3c9c5970de91d2e28e91b681e7147c079467d8a2a421a2e5c2a7019916c67238e4d08ae391209ac1e3020a0bec99481348acb144c2b283b287db0e841cf82ce871f0e0c09581d886bb04ac0ed42ef862603bc0a941e18d6a0e4a0d3c2f7055e0b1a0d2c50d007e178495180b28247048c7b2904f2089048e09190590a763d9a091c5370a6a3daa01bc12302fa00da08dc3cb07d900de0f2803703c6048c45e88bf0016046c1784175879611920a8c5b107320e3c2d0861d0c9a49d4373412385e200dc0f281e703c629bc44788912309023e368867a806f023c01b815102ea0e0c09181db0b6a06b41d382ee82a300dc1c1815106b207841848337034e21bc1519413034a19f20d3c03728260e0c1ac81e106120cdc0d281e703d24ccc027829b0b9505460d2808f006e0e0c3c9815106ba069c0e282ea86bb05440d281e703d20d4c1ae886910ce002a1aec35d034a1d2c01b415186ba06940f3815107520d4c8b5817a82a300dc3c9835d034a023c1c181e703c220fc19b80e702a20a7414d804e8f270d740d2808f006e0eb41d3830b18ee20fc3c941a79f82069a41fc17724cd1e4e027874b812e19f60f3817b81ce05460a8817b0015172e50b8a15046628621aec1a5011e00dc1c181e106ba4ccc1d68254843f087c2a3c793108909f61dc83b50c3215ac2538442834b00dc0bec38302f9023e01b8383011e05f618693fa811f00dc1c181e703d2023c05b8869009e219c185800b02460baa047c07d011d05ee44c82331139054644d8233113d039e45288a70015023e01b838303ce07840f4941b009e285489e8a170466504c50c403783ce039c0f181e91426023c03d8a7d016e00dc44a889302f6507c541408f83c6079c0738895112600dc0a8808f14fa172c0d2835306c20d645418a8f150208cc53f854714f607cc654817d04fa19f22a3d15d107d069601b80e703c6079c44a889302f600dc07381e303ce2254449817d031a034497c415183d2078c0f380e714260a8c14e8a7d14fe08cc541803703c6079c0738895112605ea073c1a502a2039c47e41a582a200dc0d281a301ce07841868049029a04fc25483b30a8e1a9c0c645478a8e08b43a5486f87022b723a5c4a90885159e151825482a30c342b3815125f119f699f8caa8acf0e7c176427d83c60c9c3568ca503e623cc47a8b6302fb05f40054151806e0c34040827d03d2078c03e886d10de45740bd8151147a20fc1198a3884fb07a40f1807d146d00de0f481e3006e19f43a5856711f202dc04f8a3704be0a641ae827c91f319f43a58567061a078c0d381a906ba16fc47b88f92851159e0f180e70ace23f41ae82a300f609523a5c67d006e079c0f481e3142629f403d80bd011d19f601b81e703d2078c33e83590e96224c44a8a13016e432c0d3474b86b215ac9fe467d806e079c0f481e30e9602dc50988fd0ad60c3408d80e701d60c8c0d583610cf91d2e3a5830d0ad606a40d6813f282923f60f481e310da21bc005474b8ad6078c0f39411150608cc53f8a81112a224c0d490cd107e508c53d45cb8492093463d408f86ba095201bc83d283a00dc023808f01de03c4073813f0092078c16885670b960ed448888f5121624040f98c9d1902325c6538067077a478a2e5c1e3107a507401b808f01ce159c02380ef027e0c3400588ff11e606f40f985cb193a32941928560811f00dc03e808e8acf23dc47c800a8ac32414483800a84fb0c340f081e303560cdc2df838102a623f447d8cc6811f069c0d483a90b82032201bc83d283a0c340f481e3146e509c0479129034e06a4521839f07520d4c1b085670ac228f45238a41148a08cc25886ad1472334401b827c811f509c0f481e3107a28dca0e82d1027e03bc047913d147208cc51e835327fd023e0f181e9147628dc0f381e5146a07cc64e8c81192e019c01491e3268e1d2c882875f2242023aa13c1e903c621bc436941d284e07a40f1856b107a28dc53c885b073e0ea451e823304ee28e2a14ccc702a5509e073800aa83b079c0f481e3142650741ae807b233e17040d6541d83d2078c0f38a1314fa50445418233283a29faa12c29d04ed508e0f98c9d064a32928cfc07b233d507e0f381e3283e08cc53f5267834e499c07d542180fa4ffaa0fc1e903c6079c509941d853a45aaa0dc04f06164ccaa0cc4a900fa15ac22351e38052478a0b7c53702dd4fee08e82ee999712bc9fd4cc78236002a64cccc719321384665541783e63cfaa0ac39f05d531c60158c70a6670d7419b82a12665504e0bb941186a64442999c2a3009d478e8f19332a81f007c384540d87ea08b2a05c03315dd07b60f68750a8130dcc0e048e5861223927ebc02b25391c9613582088abb1b4499f86bd0b1215742a643c18e4a1f1402283c1026212ec07d4fc181ee03ec2b381ac9f4f15742c483b29f47004410a81fd1e8343bc1d840f381e6054a79fc5391e8e3d0429a8f3e8a733e9c29d85391f453d4e8ca84e11f413d3e7a98fe51e9e14ec7eb4f539ea614e429a8f4c9ea73f047a953f58ac64fd2a03c4f709ea14541ec46418c8619042e9912aa80b12bc33054038ada06b2a00c68b1df51eb63d68864a7ff15ac0d653fd81de06aa9fdc2ab0191))))) (q (q (q (ReplayFast.packedGroup 6 0x19e418a81210b7e16d42a7852f1096214442a884d0fee1fec3f8876b033e068406b80df01b60b3c1cf8161136222c40ad8157122e07745c3876882c30794003816102c6057407385610646047c08089af0ae212c427f87bb09ce14f47f284c3089e0f849b047798abe15ac2b481210ac6257c4a987791b5936ce0038db28ef304842b4895f0ad6230c1a6855f12b2158c33c83150a9e001c35291770d7614bc1a7837f10aa0b3c198876b01ae1de40c34dad800e36b44a48db3869e4f7a6d6c9591186001c18f81630d5a062c25a8f728ed31da46ed83251b691da619483271b5d08161028dac8de71dac0ce443b840a3d0a1e9cf7504923d1a102c247049236ca090c56906ae16fc2da8121146206f65398254824306f4325856306ae19e418a82cf040a035c09085bf0b9e0e8c15182a108760f4c33ec6010d4510ee44483ab0ed6215429786a50d5a0ccc43d43d38ac604841ab8679062a0b3c06b82050c9606f41518299054219f42da85bf14e60f4c2188283074607942b580070a5208fc21d83ab0ed21dac38e88550a5e1a943568333136a062c24d91b7016910ee2b1843b057216fc2da854f13da281c37e849b1cd227dc8a48979140e173c31f89dd0146022c3108e3d1cce1b6600f8a2487a710ec0f2854f0b9e16f44f68a07111225e437e849b1cd227dc36c83d30c7e2774051808b0c423a3236cc93f1112281c2e789cd00a6180401f85df1af519f61508299054607942a785cf04b2181421c85bd13da281c4448979127e1bf424d8e6913ee1b641e989cd00a6180401f85df19dd0f4e2e083d30cf91b664bc8889140e173c31f89dd0146022c3108d9287a7281c2df85b50bb249f4278808b07a627720dec64b0ad6081429483570b7e16d40de860514e610e4217911d0ace09541d18283053246c20dec56b0c96239c47686f90ac6236c1ab8679062a0b3c00380f9040a14a406b85bf0b6a153c12c8a3100fe10c41d18299054221ac46288c103d2126c73488df05da13d4465811f0402061c0de46cf8b7e1a8a325c2a50c2a28c2102c2050ad6157c471420586ae158c33c8315059e035c102855f140108160c7812106ae16d400385bd075618143b4876b14621c7442a83a305460a64152852f0abe220c4b989fd0d4a455c1998085010e062c0ee891682430d5c2da854f00da447412c856704aa18141d1828302ca0a6415280d70db215ac2af8439085e46c409089fd1402220c4b9834d0b5e126c367815910a60cc441791770c96186c30f86f3140504861ab806d223a159c12c860504aa0e8c1418299054a1b642b5855f087210bc8d881e50ac6059400380f901ae08fc15c85bf0b6a153c10285af127e27b44448979140e126c37e8121134a08040de81871cd24f744fb4e698ae212c427f8e69100506f619891771e9d04864bc8889000e06f4090811d13ee027c0c3891f0962021c7134205800e16d40ac816302ba0cc443d856122ee01c40ed811d040946c62e085bf0b6a238c47688c110d6231447391b109362c1c429871d105e192c8d788010c36188446985d911ae10542448035010a02ca29cc6f1140508160ac816302c214e47a78993125a081485051b78d4a1ab479f8f4f042a24b28d8c6a50d5a0ccc46751a79be219bc6e751a38cde36da8c2c2471e7d37563378dd48ef31de40ce894902b244c61be9130a28f173c2df85b72612461428b85150a3213b44ae894b11320bc44a391471c8e01441538b8f045146162e7930924be001c4aa83db0a420fec291895d04562264492867f23464b244a391850d1604242ee8f1d1a564cf477d51a38b9e0f6c291800706124f9417851858a462264290895d12aa001c96489470d16042479a5147845624942f08041227b351c6bf82dd1aad44e618285dd0d3144a614b80b2a243161c1d95115838a04a2106c18706a60cca08bc02f05b6083487c8116a1d3033c09f81288adb15b41b081aa8f331e6411d50cb8a2613c2863cf73064e3d6285dd05900fa03e2521c34f066d21be521886ea127290c8dc44cd948613322b2ca430ac9421e52193f8a0b3290c9fa504f94864f82424ca4310913e9e5218fa69fbb290c9f948e594862392539ca4314e53f065218fdc9ed7290c9424f659486469a52cca4314b11d46521875088e7290c23942539486094a268ca4309a1391e521931c9c8b290c9754cd994864b921f7ca4307dd32de5218cb699a3290c8f24ccd948646c2663ca43234532ee52191389967290c8a347bf94861efa1d9ca4307650cde52183369957290c1eb93f3084132a69059299240d1f2e03f9352805b00b43e54b1189be171a055ccd9015529de53b8b10994f135c9064ca589c2472264ec5eb0d45325e874823c9903091c11c4c7b864a08da63bc3b72799106602f8418983717240024791a11600cc3c84b9380661c441d84b6388b642da56ec269212643c2541cbbb17b602345b34a81803a1c5250fca1f21e129fe00f81fc9487290c6598667197529f615f80148e1b1c340494a47802208548524a4588ae337a521c6690cde333251ec4db228128ee12382bf128928e651c8c1b020e2dda51cc109020a2e4a51bd1e9143f42448fb4a19830e0cc23e5c7cb257928561db9108920f46f43f04901a17608e247ec269190d23e6016911491eb00949d848a78082287a44fcc330661) (ReplayFast.packedGroup 6 0x1614003818d065236b419389b10a6a3dc20e9c0070b9e1ba40e985850b22163c6b7827b0c760a7c8b5827706f61b0c0c68b870cda36cc1948f6909de3bba6d9d06509de3cea336c6c3000e06346d682db120619b40d98f769b5b40ac1948f5e9adf074c2c786e90b9e190c6d68e731cbe3a44277826b1add36b62e781d30b1e190c374826912d6116c831902909de35be4f682f105b625920e9c6e90b9e0f74739826903a625ac22d90630c861bac2c4906512e614d482b41d38dd2173c1ee8e7304d200ac8068fa10b6e01ac003827b226a074c1788f2505b616b44cd8def1ade16242c5863b12060a7c08381b304ee228c7b4837b2786054a6b7c99b133e12dc82b46e99b5a1ba413d80070b9e136c2c285910b1e18ec14f827706f61b0c0c68b8708b242cc48689e113561ac40b48f76970f3a4c1948e2c8dd336b413d861b226a097c01985cf1b6611644ea86e913ae2e1c29a853709c2074c79d8db51ddd074e13d85cf1ade165c0e986df0c752e1e80e8b871ade06c40e48683064a3dc25c3d01d05e22e1c79946e988b2097c019856f00d614a42c4858b21ea10744f08a0f121a0da43ed87e10dee1ba417890e10f121c5c432899701260ec496991e89b6b1bac3618ccd053e18ea6d6cdad04d236ce72f866f1d0936b62e7896b08b2115c74886430dd6162474989730a6a3a126bac16507da09e26b7c0070b9e04a4507812f0c8630e61868b93870a0bb25c3c2db132d296605c85cf07b648fc2c6846b0765211e00385cf025204bc507830d014e0bb44238e90941f001c0949259025d183678280331df6029c050825f0b5a27f43068daa93fb08540088b928b5b091c00b85ac93db3c54482c66f1e65234601a803d0076260449485fb04551fee987900281c3038406e888e86b70c4c1ad453b81721294205853b08811de62e784a5094e17f23b4c007029a03e23b1c22b0b9e148c18b93e88d5b3aa47568d0b1d620fac10c892e8d57001c09589eb13c622b44cc81092801184e207853d0c2634d469b83e50b81184e29e82191ef60fac2e0c9cb0bba272229ec93b127a176c497453b817212941d985cf08e2296472283dc8a7328c412b835f0cf514c64ed83cb13950e3e1c781dc8173158c05c4157800e055a05cc5690171055e79f81570315139e759824d1b2d130e61c819c865314ec19489b088770a841a8c35104a910e602382268863185412c43d38eb623421c9c0dd027907b61af861302c30a9412b4157800e4f7a090c29904f1037e1d1825481731a042df85b50ac604842b48679062a15ac2af877901be45dc35d834f06fe0b3c198833701ae05640ab8161049202e430c8a730cb60aa40f683931b8a19bc6e14393842e08166fa819f8cde374a05cc1610ef209240ab856b0abe037c8bb834f0ad21aec1bf85630cf20c5419b8121033e3754090856b01be45dc1a785690ac619e418a855f0d760dfc19b815702c21de4124819f0662056416780d7063e10c404180b9054e030c0f681f5040a19bc7e24205842a35bc680806b25d907b649f85af1181067e7ef8df7010602e414e82a701863a046ba8269042a249a0b0c15701be45dc1a785690ac619e418a855f0d760dfc19b856b024216fc2da816103da36f4539808301723ea4155829d033e38da0f6c66f02c2055c06f9177069e15a42b18679062a157c35d837f066e15ac09085bf0b6a36dc539808301723e34155829d1c62067e13493d282af158c2b48679062a037c8bb834f0abe1aec1bf83370ef204842da824d048e055a0b0cf7d0cde3de20abc1571f1a19bc7d441578c32194c97140df833e0584194855f0ac6055c0cf81610d5a279c2b588e301be001c6d9818b0ef2431c0f68605087216bc25f82471e7907b6036839282c315ac2af87791b66037c0ab81ed02c201b4003818b1362233c1029185085e0e4e126843a840b26c4003815d072615820b0c007031623c450189bb02c61ab40b041ed82ae15ac2af8db3033e1aac35489b0833f1de406f80070ad6157c6d9818b02c2067c4d8824d048e3cfc2178fb8833f091c1928f9282af037c003856b0abe36cc0c587790ad223b44dc8a0102c6055c50786b102c3091c7a341578ad2158c4f6855f1402001c2b58db3031626e44768163218e12c44fb877901be01d4444806d0cf20c542e085bf0b6a4b34378839309ea0e7c1d18127059e04fc06640df800e15ac2af8db303161de42b485630b7e16d42a780df11da27b44dc8a010692058c0cf90c702ae1d8c29884b10d621dbc4fb8a0f09ea1bc41c9810106c606fc48f40df8ad6157c6d9856302c2037c4d689e702c61ab40ab4161800e15ac2af8db303161de42df85b5119e238c35681570ed229cc2188f3f064a09248134157800e15ac2af8db303161de42df85b507a629cc6da40df8abe15a42b18679062a16d406f815702c20b3c1cf81ed0d5a1aac29c41ed8ad2158c33c831501be055c0b082cf073e15ac2af8db30b6a26c435486f113750586003856b0abe36cc0c587790ad2158c33c8315024216fc2da80d7059a16f4302860702c226c4482815d040a07b41248f3e82c31ab435589fd122e280c0ad820501060aac19b8389046625ca0abc0df0abe055c35686ab0726280a0abc56b0abe36cc4d886a9072626ea06fc77906961be4003856b0abe36cc0c585690ac6)) (q (ReplayFast.packedGroup 6 0xf7405c84d913612fd625480b90b9e4bfc96b843d0c2248925c3c0b90766001c2e785910b1e049c05384f704f20f6497a92fe82af02e41d980071142225c44c81f3169e16442c785850842061c45883310d86055a5a7c8ab1146001c2e783dd025622bc20988a907963e8477a82df1f0d280e2c884f0940324ac08489369373253c1e5895493631e749ea89ad125e26fc356c94b01ba07cc35649ad93620f2c49989ad129d26c649b8955135b01040f98d1c8f3b13dc47687ff0f3923b6476899b020a244a476c1070212240a3ffcf171e420fac691479d89ee28e449789c311c63bd410a8d228d53234c46f83cb11ad14ee06e80d911b504d64d2898f116e280448f89b911da15541b78105067e056c06c932a80731a7c3508319062a0c3c18d804f00aa12b401c86710d5204d41e2840a83df026c89a41358172015402784ad076600d400385cf074e0eb41d08b4f135a136406b80f7031e1e744938965113a25e437c83470ffe0f742ca847d03de23ec29d836f051a04d23ffc58d0b22029c03e80c88f3b063c0038a030b1a16142c8858f0d76108405383330192467c0c6879d12b208043ff49599e9e256411989b09407173c1ee847d00fa07ba3cec92b0f3a505c4cf47ff927e24e447987ff1259057e1008f4f140622c40af89f08d5302e402a804f095a0ecc01a85cf12fa228449483c5081626b44b182010d520f744c3859302be2642354c963131e173c2c685850b1e190c4c186bb1312264431186a91fe526b62e79135016e452c38248e39dfe3c1426f8f0080731a8418d83190d3e0c5418780389033225c100889c8f3b251c03d88ca8a77250c03d88c48517230c46488c111c607cc0ab4039800e03ec05c8055009e12b41d9803505ea0e9c1d6828b232e095497c853b07760fd440c879d025600e44f18999130a254c45688db021203640f98e948073001c09589ad0072232c46188c911be07cc07081091d2926b64508899115e03840f98eb7232a3aba29dc0b90b9e102c8a5844285171a0405c8055009e12b41d9803505ea0e9c1d0806d00fe01f405b91351ade14ec30886d106660a2c49a8897125224944608343106d0a2e4d68b87118a232c46188c911ce223c467828b03e603846d64b878ab22fd441b8b8697eb0cfc1a4834517e926b64b78999130a254c4f488ad11b626b414580d903e636b637e81e7058535be00380fb00aa00d41dd83f510321e740958d6f12de26644c288ad13c6236c10080d91b5935be003812b1ade231446588c911be223c10080e11b5b042474b4d6f8ab200e45c3c8a1113203840f98766903324d444b803911811e762c88721824e13da336c3210b0619b2374c30b172519b619283270c1706fc39086e48a6b15f42c189fa83a303bc16741458172001c2dc85b7028a161c65985950b1a074429a860b025e2412305c1450cda12042c385b9017216dc65985950b1a074429a860b04d61ac6337907e8cdb05142c385b9017216dc65985950b1a074429a80070cda04bc094860b061a09a41768379031a1b0c5c3466d828a161c2dc80b90b6e32cc2ca858d03a2241429a460b800e0bc40948a0f061a0bb41bc8967031a1b0c19283271eed14d6003866d1e2a0cd6097820d82520de492b41d1828a16342ca85b9017216dc6598587089a040401782f103a2083429a83351cbe4034336847b063e09ec3418971021e259229ac26904d639cc23d8e90841b074408082f1028a16342c385950b7202e42db8cb3041a0b6c19a899b04d21384742420d83a205142c385950b7202e42db8cb3089a01ac72f866d203a09a418f879d15a107460a285870b2a16e405c85b719661134035848103a20834336901d20520c7c568826b0f3908360e8814509020404178858d0b0e16542dc80b90b6e32cc16d8335133609ac270907e83a3051424085b701723dac2ca85b91966161c806906304d60cd20a2c5cf03a605141ee820d0a6a162c2cb81d1039a0bc430582db1336265c4cf86b11ed214dc82b46b185b600bc03585cf09c2115c7b8907f064a190c12f909a8c17074c29a81d113d914d62e7814507ba074c03580a7141e14d40a281d3014e283c178825f01420a7410680850ade01ac003802f05b6240c84d8369063e0c9419381c10eee218c37289a70b120e240c682790dd63dda106c5cf028a0f740e9806b1f224034305820d063e1ac405080330b5a27f46ec80b71ab91ac62c58597039a1b0c6d6460b8b9e097c13580a725ce40a2106c5cf028a0f7480680331f22074c0358007047a1e5c3c483b12116083c10a82d11aba083478a81d1025d0836035823d0f2e42647c8901d155216b41ef93c71bb105160e9806b0b9e16142c8858f0142029c14e825f028a00bc19a8f910cda0c7c1bd820d047a09e435d87970f2a18ec36287891032191490290230ca24094124860a8cdb001c361818d1b590cd608082f1005e01ac00382db133e240c4d3909b063e1ac40b486c3031a3dda0a2c1d30b22029c12f80a1053a163c2c2806b066a1b0c35d831f06f60d5411e85bb0f2e1e244f684ef028a0b44845860da01a19bc82b45358c1a3c920a2c591000e13bc09381450cda19bc7c8900d0a6a3572336cfad20ae35e429ac21507610cd62c88585000e08340c685351b5a3ddc19290810a6e26c2106c007066a0dec10645358b22) (ReplayFast.packedGroup 6 0x15cc20a84ad136227444e382af04fe26a220ac879111a220c157827f10f5086e4de84ad10fd069e10c82dd1f69055e5a18215043a3f0a073c5a10b3e16642b780071146228444b88ab0afe15cc45d88b10de209fc35986a501ce22dc15783650676057c3658b4310ae086c8ef412380721a7c350800706320c54187831b074e0eb409181571146228444b8867034e226412b8255010210f421b80f7082a1b2425ec03f1151069e18d81570246219c18c8897062a228418788a300721a7c35085cf03e6069c340911707b222a401f89591a0d069e18c831b02ae225c18a88a103e608fc0918867061e228c01c869f0d42001c17a83a7075a0e8433880fb115a069c0418a790cd612f4364c6ad02bd12f6456834303e60a4c45584951146001c01f8b4311520abc25280e7169e0ccc0bf86b502ee2e1c45888bb112615443648089097a38da335cd0b0cc73aa410c8eb0834f02e40d7888f01c201d46cb4157824600e434f86a106320c5417a83a7075a055c0d38929126621c424a866304aa24941a1828f0172173c25283b3082a104c1e283dd126a39142c8858f0a1624e447989410aa21b22331c319034e24cc18a8929061e24ac0ab80390d3e1a8405c85cf06360e9c1d683a1094a0ecc20a8413087a0f743318257170e164449d8925226a23cc37e829106861d6449341a7834e055c09180390d3e1a8418a830f06360e9c1d683a1007621e443b866b10fe21e405c85cf074e0eb41d084a507661054209843d07ba198c12b8b870b222214439913510da1bf414a834310ea1d6604686be8cd721dc05c825510e607cc5a182af10f60cc41998c33094a1c149498446834f055c09180390d3e1a8400383150636069c07d84d7094a10520d3c0390d3e1a8418c8315061e0bd41d381a70ce219ac4958929126a1ab406e8d0e8cd7057c3ac86ad0cd6266406e8d13042e342a3acc15f017225f443b89830592261424a82931a96343428582df01b604ec4648759035e1c749c241a7834e1a02356c66b05ba1ab469e466b9a620afc68641a781720f1426c4157824600e434f8319062a0c3c0ab83c709ae1d9c4ca892f0bd2069c89e866b042e34ca3b3c767008200f44384767834e19ac6ae86671aa919ae16492d10d5a0afc49582171a250b264be8929227a0b7410b8d3c834f4e7c6a041578b9e0f6409180390d3e0c6418a830f02ae069c33582c9125621c401e828b227a1d5415f86ad1a191d566a783e51aa11ab615f82dd1a2d19ae4be89290bd235bc14583271a7e351a193c2171a860f946a242c98bd235bc14582bf1a260b0e10b8d0c851734dc5a48d34834f00e434f8319062a0c3c4ca892f130217a40d389a9055e057e0af8d32834f0c544c08319125e00e434f86a1074e0eb41d08333034e19c436889bf04ae1ab20d3c0b92449055e2e783d903ce048c01c869f0d42001c18c8315061e0c6c17a83a7075a0e8406b80fb01ee19c419481a70bd2055c4ca8981137a273443e86f9092a0a4c14589a90662068c0bb8255024e13dc164428b85160b0a0abc5e901720ecc00380f701f6035c2e783d90a1e35bc3aa8767035a01b433586c102ae21ec4d58495230d055e193832502ae085c697466b81720ecc0038fdd1f4e162c09588ed0d7a34b43358d268ecf068c12a87670a921b023aac00701ee02e41988333034630cc22141a783ce24ac4948933125e24fc438850f09221be41a3803d027a1d543ab87a51006069c2a9892d257224e2194c00701f603dc06b85cf07b202e424785b909e204ac164825704aa10cc0d1833106ba15342ae88ed0f3a0ca42f48933125e0f2c49b45e98076010443e43299a5a34941948d1a8593173c1ec8db3059226049ea85e88593173c1ec82c9132a252c4e1887d03e6042401d8d1c8593143c020813d0eaa1e942f489b903e60d0c16445e9808234dc6a282170bd136ce2e783d91b85048e01c869f0d42001c2e78319062a0c3c18d83a7075a0e8409180fb01ee135c338939507b236cc2548db49b8724a44978a01135a1ffa6dad395019a068c03d83310ece1b047d386bc9b67001c07b88a31142225c00385cf07b222a46b784a9055e033407381a3066136b62c786ba9adf341c68c815e83370d140cd4d4d8a16143c4df476786661d9c4be892912fe2604020815702be0c9c10b8d3f85ba35fa193c3271a991d9e3b3892b125e24b41578d191a9e35441f28d569a334bc41f483eb1fe9341e6998f8707d23e2a3b3c7671292264c4d481f3008234cc4accd3d05ba34c23b3c76713620104157894b03e62d0a3b3c15703e6251c145c2af02bf350410b8d5682af34fc699413582b63baa091c0390d3e1a8405c80070b9e0c6418a830f06360e9c1d683a109521f2c1d980cd019601f40ab8b8707ba04ac20981350b16165c04b81cd08420cc4361828b02be03643b3897112d625a44b983cb02451d9e4ac8767136208045fa8a011d312fd616d82dd1d4526c6495804113291d9e688866b1a31057e4be89291302258c020815e826b00e435084a90d3e173c1d083ad06360c3c06680cb170e0f74209800702560e9c18a83190f9601f40ab806d01720ecc17a80a711da097c13c8bf50b121bac827818706660a2c4d883c70ce204d43b3898927aa048a3b3c55b01b21d9c2de8d071d2e3a7c12480250022321a4d8c8ed0b9e))) (q (q (ReplayFast.packedGroup 6 0x16f44e745698ad2453a8a8c6eb0d460eb4330513f8dee44fa8a7c6110881370e1b98dc2a29307cc1f5512981b2036c4c25125855208a25facbf51d3126fe17889d1137e26044ca88a91386037408486931d453dee2e792ff0cb90fae689828b07d60f9c7cd43938a160e4a689cd351f2a08647bd42c39a260b0c685511799ca33bc10b8ce68f671bdc3d950fb8af215ec5ee4a958a0e143c54a431b8a4a0c6c3514bbd8c521bd25dacbb506e20db45de48a7a1f6229c52e50fb807e00ec55644139afa104c6a44d7d842a085c6be50f586ee1b92863c2b124d9420628a851723a541962c793b89fcb47048ac8fe4a057129c1d9502788460eca7f9c2171d593f961f291a09fbf068c07b4fc5893e12b40504b898a6e2e227e1c3db07b2127479d4fb9827e049a3f3c3df045905be0f281e302dd151e25187e6844317842868d2d0a8e08827d3c66f1ab93e763338d5c9ab719bc6ad4f938cde33e27bec66719e53de625480ca993f471c64f91cc803b00746af800f1d99007600e80131a213dde5918e6c9eeb17148924bf787ce2fda7b9c33b055e0fc43d7832a9ed3148c28f85c50b7e3d3e1e384429e8f0bec08481389e871b2c8a684c49e7f0dec66c48e5869e239279ec5871de93cee2c690929e070ff4906825b0a26158c77fc58d1deb12741d944ef89de11c41eb4ebd873e0ea413b4eb787724332350c6a1099e485a759c18d030e0d4c97c47e781361f9a758c26b24e53abe1e3849d0999011693b80449d5b45440fe4e9f842e0b748a88a7e9d2f093c5124e95830e2a5c0c54e9387ce08548a747c587d608748a743bf8f8a0efa734d26901f1392628c80f89c5b02fc0504deb87ba4d2c65941198716046268dc57b1a352a4e2bd8a928ecb036c2ac87650339075e0bb81d69bb7213429742e985f20804174415589320a22024c04902a905d624881748e7b079c2ac80db0e79371604c838c843f177410f913898e746bc01f85df18e5370e2c1808d0c464e0a6ddc317044d1bc60b3808d06e61bc23d6c49324791196249862102ce43ec23245758aea0dc434486e523f21a62172c6e50f5a0b926dac36f0b02070a6d9c03d05f6143c09d4d9797ea262474b4d458932143c01e82ff01b245f21cdd31b233233da1cac395072e0e6c27dc4fb0279335e00c8cd694731694419875b027204f401e8a3896db0d345b64d4183ca156c93f83ae9a7f17d43814d3786c25082200c401078d34b6180869a9a5317643514d25873e1bd268fc69d07653476308865e9a371a1c3724289810e0a2405945098a124b3a5e1c1e3092a02242c08f6096af0c6c292910a952f0df40ef41198b2e076a075c11901d51f2e25487ca95271a4c3724a7b94f62d5c54b810f15252d5e0828107178529ee5b08a7b02122d5a0bac57902e9341e37e917899ef126c8944b87970e3e741268dba970f09241238dea87270bfc1c94b4f81ba2d0a5a4c10702752d0e24c82ff252927867f08e48938f0d3c1bd83369367191c4d949b18ca218ea4d5c45704d643d24c7c5d325f517a6290849f076512f62f484bd10cd262616f8ebc88fb11f40af4803900648746954959852a0a344ad481992d6276430f89e082f7001c0bd480388fa0b8c6ae47679032228a3acc63104f11bc68b881c28dbb0eb41d0913504f2021430d92ae8d93013c25680548d3f173c32a86008cd722ac02089bc88273fa410e8f808667268493e88788633173c32a863e861f173c32a863a84370b74073cf0909be3c3201cc0b9000e0c64187831b074e0e8435080e704361b74209892b112e00e433583b30b0e16542c68939024e23cc47689370d263c54799866d096224b449a83330ce21aea335c4a3093e21c4194c03d125d00e618c831b0826086c07380390d4202e4187866b06520eca335c8971256001c2ca858d024e23b449b86931a55104e07380390d3e1a8418c830f06360eb424e84128b430afc69c447d85be0b6c6a544138172001c1d985950b1a049c20988a3112622bc08781a6882702e41d9858d0b2a23b40d3859f007626c443c841308fa032a2cfc59f1a51069e0d3913d0b3f347410b8d1e834f055c0d38ef10b37087478141a7842a069a10dc0e700721a7c3508319061e0c6c10d83290172001c1d98cb30b2a163445d89a7024e23b44fd859b0826238c4e8804102be0b74695459b8b2a248c1d683a108f611f413c80cb12f622341008087007633da194c49d01cd086e05c89410247127465940e780721a7c35080b90b9e0c6418a830f06360bd41d081230ade16642cd83b301ce086c49489330afe15e42b98941126e24e4378827f0d661a944968681127e0cec23086cb09e2040442891ff0eae136406b813884371a8405c81230ade0ecc2d0859f0b32173c18a830f05ea0e8410d897d130615fc2bc85731322261c4c486f104fe1acc352897f131e0d941a086cb09e2215c1ec91df095a0a4c43b421b87420bd418d830f062a0c6434f80390246039c35080b90ade0ecc1d3821b0652057c0038997055e1b244d580f7066205fc0bb89d70aee2432194c1230d4202e42b783b3094a048c2bc830f06321a7c35080b90ade0ecc1d082f506360c5401c80e70436001c2e783a7075a0f6433587590d9203ec26b83288eb313c44cd466b82461a8405c856f082b12a41d9421b808200ec0ab821b0afe) (ReplayFast.packedGroup 6 0x9a44b6427fa7724cfc3778a4281db1b4430c84a70cf24a4c18a86a5075609fc35e93b9063e0d3c294855f01da194434e85f70bea17ac32d85d11e7a0ecc6a1933b138e333419b83d90ade162c2c2854506c6029c09782e50fda1c8c26347ed8f8a074c80a9073212a3db23e2c4e305c6266a391d301028a2c4499242e5825e18b438f82e51edd1c7e7a68f4b16223d42172c1b31206244c49188f30cde0be434982e48c5b19bc72040eda5261b4433c831501da1a8a2d1c825143a284c0468a16898f38747108e171356386a1a5ca7714e2043c0848a6e8307155c264914d0d8d03b6263827f27724a4c36886bd069e0eac30c84a70cf20c5430286a509fa149429085170b46060c11880ed13ca0f1c4e0861b0ca618b4472833706c60df409680d501ae08a487187ed06962a2438f84c88b471b4433c827f27724a4c35e834f0c32129c18a82cf0a4a16dc2af89c50a9a10cc73444c784fe4ee42af92930da21af41a78619094e19e418a933b059e2714391427f87561b4430c84a70cf24a4c18a82b9098e157c2c483b30d3a1494290851704fe168c99d85d10c5e1bb432983c707ba0bb4114833727ce01541ac82cd0e4e24dc4cd88af1386278c46f8d6f034e036c4c447278f8a13842718f5320621c9c82f47c59d361f1426f91951a463c847848f17043a2bea3e2cd2b1df63cd478e80130f89131e3688619094e0c5426343ab8da21864253867925260c541d593b9098f4cfc1bf834f066e196c32992e30b6e45421d5c4c70ba202e41d584db26761b4430c84a70cf24a4c18a801d0d7a0d3c16789c506622704888872306f60df41ee80a713621a7409783b30a8a274c54286691e192a162729055200a3d9c84a8fd093a73f8c0e9906a938b15240bf83b30a4a03e2391c4a7066227044f2862b86f6190a00ec4db26761b4430c84a70cf24a4c18a82b90b120ecc34e85250a42449402a83c707b64f9c2d186ed0ca60cdc166801d0e4618ac2728d791f5a41e43e2903c8e473bdc7808f1f1e323a4c693462ba00a3e648288ed5192a3f422d1d3a70cc1131e36886190cf217ac26386c104fe1af2263c6d10cf218642f5831b0756168c949834f0da219e430c85eb0b9e129c18a82b90c0a1a9426383a306fe0cbc1be86610c564ee439185d70d46157c11685b70a9a10cc9ac837909b604b44e28f0d1dee3cb47998f011e3e3c640198e9e898f4a4c1a786d10cf218642f58315066e194c26389d30661271627e85210fd927062af85871f5d255e2928323025e162c1d945a3a5261b4433c834f0b4525467928f2b08b2388a3f6c7ed021e04245438a8514de1dac54747ed94e21fb42be810715222a845518aa50dee1fc62488d408fdb2de45bb8b7d0ed715e424886f91a8116a6272850b8cd240121d5c6d10c32129c33c9293062a0eac285855f0b520ecc2c486bd0c530d3c16745a98da21864253867925261a9427e869d0a4a145c2d483a906b20d3c33086bd0c5217444f18951115e036c46f45a9a5261b4433c83ab0b470c54167450b862a4ee499f837f069e0cdc32d8653098f1a8c2db92e287571b4430c867925260c5416687ed09fa0eac9dc933f06fe0cdc32d86a287571fb427e9293059a035c3688619094e19e418a86050abe0ecc2c283ab13c6255a1d5c4a709fa157c1d985450b0a162c2a48f3d0b52168c18a86a50a0e142c4e086c710a2214c42a87f10e3a1dac26383bb088601b41d589c527fa508454e8a8b156e2884044828f0161271669f8b2a93830c5469f8c488fdb4a4c16680d713824a4c16680d70da218642538679062a181435289c50abe0ecc34e85250a2e25442e8827f0d7a274c2a689e50866186c329862d26b2449419b836306fa0d2c3f68a898ab2155c5a347ed8e3e13121a5cc0b1512315c5ce8c5917be2aec5fc82870696160c18187b28e3f1fb438f885910aa1b1c5d285ab18c5279633083a30661274e0c1817f01f109fe368861904fe18a49d449c5a5260b3436886190cf20c549dc933f06fe0cdc32986f493831b4430c84a70cf24a4c18a85b713824ee437791510cb60cda4e0c5b70da2186433c9293062a1a942c2895112af32742e8495193c627dc71d8954929b029c097894d138a255c4fc89e50696155c2838f42929b2534280895107964c0c82a8f671fa2425478f495193be274c71d8950929b27044e7894d09fe38ee1a585571e85350e3688d430a92162435e834f2221350e18a8b93277104e66898d61042e350a056c0ad0a2245ec09c4d859b0a093471d40f3862603ca380c5df0e013f0e0198fc28e3309a48f4802b0e3146460d180829f871c948488eb09d730b7410548078b9e02e41e3844508864a4c36885c5094e19e401c86190f934fc435146d38da21b4c2234723a48e4fda0fec0632575010e008821907d2009c2708aa9233a1f2417082d50e461dec4038043232207f42f3828f22ae0d0c9b34eaf88e20fbc75743f387e63f0a3dac0a10f6a028a010c0110041063e39487c100f20f0c0c793389d3b0e1c9744aa7842a087475c4a91954e043c5484e9b9d363a747515187825a04ac06981dca30b02640ef517d89321eea8bcc3cb011239ca3ffc3cb0ffd45c65878b3b0d262d0274ec4df1d3943b6771866f1d950e4e1c98c7521d92a260f181e7151145ae19686bca2b3025c931514f91aa)) (q (ReplayFast.packedGroup 6 0x114e94986d10cf20c5400e86a30d7a4fdc37186e508a51ea658586931665114e94986d10cf20c5400e86a30b7e16dc9dc93f70dc6114c88d46e587464eea371d3b90da21af4949801d0cf20c542a58ccd078e0944324417f82fe20f2229c4330a990ba627f83ab109621643b787a90fee1b943e486e303c6043c0e1839709d60ba42298c088dc71be45708bb30dc62e6a3e4c6f918422c5c3718c2a81d30d5c18a833706c603a408087c90756212c42c876f0dca31445d38c13011a070a3e4cc11174a318c6e18c4e81d30c8c074800a83070a5c0c147bb875616f44298b35160628bc56b8b2b0e3a0234143849901611c8e1ab8315066e0d8c3938723173a315c62a8c231676078c37c8b6d052a0be41a6924c8e4f1c9c17c87bb0dca2d046078c5f18ba0d3417487ab03ca341a3ddc85d10be21343d582e916020ebc6064727984e2dec5fd8dc318391c8e1ab8315066e0d8c080832301ae0954036807f0e462c3c2de8c248e47043c17c8a4115aa2e8c5d0829710351b3e3918bdf17822d7c08786ce8e471c7c372885d10c621343bb83ab17d22f1c5b38a8317b6043c6da471f97d62fc45ee8bef15e613fc37c86e389263502367cbe516be2ee46e18bd48d4f39841188e748cc72b4c516808715fd0b0e1618aa70cc5196e27f83968cb3021c74446538a0e3502316c1b109b623b408788a28757155c36343978df2155c1d540eda52600741ab86d10cf20c541dc83b501da0e5c2fd862d04a21a8c324c5bf0b8a110a316c315066e0dfc9dc86a30b7e4ef22fdc6c10d7a1624367854c8b070a94330454f8b064cc43714397803a18541cb44838b0a13c21d5c7bb109a1b1a1d2c1e90a0245f21cbc6d10cf21a7407683b50772173400e9293062a0e5c1d2854f0c02101c1d58253088610362da855f25c50eae3688679076e4a4c18a801d0d3a0e942e6854f0c02101c1d580ed107a176400483570c0a0e8c12a806d087e01fc539804f0ade09fc37785870b161af4472837b12ae103406b85bd13de28244fc888b09fe120a2a7c0ed003a1b4441e86790d3a176400483b725260c5430285fb0f7e0a8488e806d087e10dc03f8a73075601442b7827f0dde161c6a1858b12ae1af406b837b229e10342de89ef1412222c28384838ab203fa206c8bf11d2231c46c88e1119a0ef608786f0874b17341d291450c010e961da83b7094a10321cbc39704a6094453992410b0e09fa1cbc5cd06ae095488e83a30532180431e91f5093e32cc9dd917681db0ed41db83b90b9a4a4c00e83570da219e418a86050d4a05640768397074a17ac3168483077a176434e860104a60cdc20684430ace0a0c01a854f0b6a15ac37a861b23ea4d2498880d7010a194c36385af10a623a441786488ca728241cd888a8c5b0d5c1de87be8bd70e2465b44838da219e49498315003a0d5c1cb83a5076a0ee41de82530d9e110a1dec00907460dfc1c58255010206121d2c3b507721b4435e93b9065e157c1298442872f1b4433c9293062a00741ab80ed0b9a171421b84a50f91060e17c820118e503b636882a5199a0cdc36086bd0dda1bbc2a180370b8a196435140379a3e198200ec6d10cf24a4c18a86050d4a186425380ed07720edc1da80090756060c00e8385074a165c1c583bd0d8245dc22183b30a9a01b427e85250a42056488a8179230e447c04186531ef20cdc01a80370672120c95989cf13de277c4fc88b9106e15642bc849101b60e5c881448391ba23bc47088d511b21be42ab86c70af2124493f43bd830603b41dc83850716165c36886190cf24a4c18a834f066e194c9cd43858da21af49dc855f0b1606042a6401d83061b4400e86bd25b64ee200ec18301da1b4430c867925260c541d28119071a0074666829f245100760c1811902b21b4433c8619094e03b41db83ab076a0ee435286c122ee05e4221806d003a27e495988e0803b4a4c0c186d10cf20e3430c84a701da0ee41da91770886046436081790b9a020c00485970766149407c80b70d3a0edc15c87270039060e36886790c32129c07683b7075600249498315070a060c35392c70d790e1625386d1025e04a429283850d7a4ee41a788e50abe196c32983b30a9227921c2c385100a350c32886f48757145c13e91b5277109f62af85850765060e94986d10cf20c5430c80ed075609f40c143ab876e0ee425386d107560ef435e85eb0b0e27042418653199917ae05380a1053a271a1dec4a707720ed42af844300120e942c486b90142153403e818487574ee499f83a5069e0dfc05380a1053a0cda13ec3b709ed060e3688619094e19e40c1827d0ca21a74971855f076509f6368867925260c542f586d10cf2186425380ed076e0ed41de83ab04f917ae36891250c310ef6290840a8757014c02a8ccb0a4a29ca13ec0ed076a0ee43688619094e19e4949831516ae104413e855f0886153448c82e5a3220b3a13ec0ed00121b4430c84a70cf24a4c18a93b9267e0d3c1bf82cf066e03e4329827d034627920c1c6d10c3219e4949831505ca196c13f854903050b962db86a2830703b400483b707721b4430c867925260c5430286a50ca217d432d828104fe14a42c486bd063e0d3c4e382cf01ae25341728f6f0c5a1c7c8c081b31216244449089150a020ef40c142e5960a162435e89c70cde0ee41db82812606) (q (ReplayFast.packedGroup 6 0x17641cc8c4b14da318462d8c150a0e124401f82930116046c3a080b287331b449498679062a037c07681510ba2491c1bc85ef18ee1a741ca8107003a0e5c07f85d90c0a0ef41e38398877b29945358a5714aa0f2c10086211fa50e6614a83bd10661ec441487e309260e64229cc0d1822301427f803f02350e6624986210116118c0dd84170b7d0546368867901be1a740768395020e4a4c00e839701fe17641ab83150c0a173c0a882cf0c02035c25283b30ade103431b91f508a6028c1bc839913ba281c44489a512f2022c10086211c99114e03f8566881b1b042c486bc87331a941cc8853105e103443f912f13b11036352839910a620bc4288757081a114c14a83bc88a7239c4f9888513d2079424a865a881b0d5c41e81d1199a05dc14183bd116627cc48d830310210ef6249864e87332c1c1d58b6d13ce05fc46d43978d3a17643688357062a18142f887bf0ba20b3c88e80d700da01fc53980810dde1af431b83990b7a231443588d7072e239a1ccc9dd140e22244bc8397811649f21cac0b9248e1032083c49d1e7a32cc9dc40ff8da219e406f869d0bb203b4949801d06ae0c5430286a5020e05442e88c77248e17bc1bc91b50d7a4ee431b817f04fa161424784a909f2040407f811f06fa0cdc1418395072e2f8c5f88bd3178e2bc454d86f70a0e0bec5ed857f0e790e5e1d58b6d15d50e5642888530eae20bc3278bd11532293c6d98bc481ff03fc2cc8395105621343638bdb0b022d9a1cac3950b02292c8978bd8872b2d944008b5481ff0e545748bcd14962f645ea8bdb0ab6141c07f4395872e0e545f68bbb0de22d9a1cbcb5f17721bc45f0439588a60eac1cb884b0a0e1dbc5ad8bb7262629220a8c5cf017218042528e4520ca0eca083c0df0bb203b436886790c0a1a9408385ef0ba224cc49b893f126a24ec24985790cb60eac1cc8853105e193a083c3950da24a4c33c831501be263c1bc85d9003a18143528385020e123c25481510bd6114c1de8bd716c22f3c5ef8be90b0219221dec3bd0af215f45ae43bd877a196c5ed8bed17a62eec54183cb08c90ef65e08b5f17722f541de8be088a7078c0f48a3482a3041c247845301be263c1c286d1252619e418a83790bb2007430286a50d7a18dc0bf8bb502a243ec36784c70df21c7c3498ae3177e194c5e0471f8e3e2f920a8cbd717d62f3c5ef8be917ce05442bf86498a0e0e5a083c0df131e18041c2810708a61b4420692930cf20c541bc85d50d3a007430286a5076615bc2c485490d7a20f431b8bb50d9e110c036807f2692029406b864917ae19a49814649898e16f4579869315c5131e5f88693178d041e36892930cf20c5406f898f06f20074906822d0f96041a229c0df131e0e14368840d252619e418a8379003a4ee499f92e306fe16e413f82530546110c906822d020f4b2c53d8106870b1bfc1c24379a442075e1bc82ec820f0e5406f86010baa263c368801d0cf24a4c18a86050d4a04b422986bd27720c7c294855f02fe18dc08380a5098d041e04292ab020e43ec2d18a8303ae141437c848f1a821fb231bc37b196d075e95585a31506075c28280d7045a1fb42de85bf80da110a27dc823098d114e94986d10cf20c5400e80df0d3a0d5c22983370dde06f2229c0df0c0200741ca85cf01da0e8c12893570b6a16e47a7439581be1b4433c869d252600741ab8425085e30cc1d9854527724cfc377833083af168c95585051d361fb431b80db04e22ee2083ce1711c64aaa06fc6d1252600741ab8679062a181435286a306364d8c9fb85c50b6e13f422985eb03ae13ec2198c33107a16fc083911d0c6e186c06f86f4820f20f41078057020e19240f380410ed61f2440287f10af212441cb839514d91fc659c87f118a50e560f38579072e2d4460a855901b6022c1ca4805968a31843f8c7d718ea0eba3e4ca69167e316c62a8c4d09321be43f8476b80821f22324c20f00ae192424c876b14ea2af455f8abb156a1bf43f8c5791a811dae24c81e90fe22b0c560876b15711fc601f87c98bbe17ee6bf86671ae5041e41e81070c922ab45598aaf15622aac0f487c88b7f0a8c06483370716029a27dd2930da219e418a801d078e17142df85fb08860dfc129410783ce20f43f8810701464c12083c4fb188629746208c3b188a30045c886fd0ab6041a27dc55901b613ec5318c47189630f46018b970df2041e1b98107178513ee37e84fb14a6296c51f849306e6023452f81e70af2041c7b044fb852a0c0c01d8b6f093613ea3f8ca2b165e2c9c5958b3116521f2624d876b8af2196a0c8ccef032234ba31bc7ed0ed629245e98bcf17a22f342ad86368ed71dac3e484990df22db46a08853105e16945f3857917b11dae5268a4b0ed629423f6cae915ce289c5758aed15e215e424881e9072d1f265f18be917b62fb42ac86368dcb15e43f846378af218da324ca211422287450d876b144518d62bc884d0749075e36893f7252619e418d83150d46075c360841f0bf74a4c00e83570da219e418a83c70c92020416780f901a217ea0ebc4530da219e494983150d4613f42db93f726c60c6c076801d06ae18141bf87bf04a60cdc37a82a30c3618d42e8805726760b3c40380d701f20bb49f3847903ae1f2425e86e508fa23b445147c9925621c449d889705f628e2372c4bd0b3d) (ReplayFast.packedGroup 6 0x98c13b896486e3083417880ef133618b4079897d273a03bc178899b021a269c1bb853503c61a940339095213609843378fad06370aec15e87b285d314d417889a721ea218c3bb83771e0a07540e18159010a09a41748964841b03bc00382d1025e08344fd810f1209083629a86a521ea217c38d831b1e0a0834169866d0d7a26bc33889b70a061a5a18dc105021e22bc07982b1130d083618f853521ea218c3bb885f0eae219437b836f03c63c1477d81d503860b4c0ac8067010a09a4015820d05d2258c15f82bd1b2e477c26b82411e3a4a5c11b42e986f63af4198420d869e03cc19883a106f60b3c4b8889d01ae2042077c6a51226248c077890f041a0bc448183710d262a4c42f875706360dd4174889311da141417d8f4702763c1477d80d7042a0afc47988ff062218a2174c92301de243c106831b06ea244c35282f112060dc454988650d261bdc28f80f311fe0bdc1bc82db05d23e0c6578fd5057a0d2c8ef86bb27720a0c120835524350de6178890305ee326c7828efb057a477c1308241042223ec47b88f3062e3cfa174c91305e20ba21bac91305e2240c3498f1511da224c28f836b201a0ba627082e886d73f2405c85cf26960f741d9814508e2405218dc9130d4a248c10682f112060dc454988650d2603bc48786f7000e1af42b0831b11da224c07988ff06760bdc1578cb91f923e448ef82830482084447b88f303da36ec023891b052e21b21a5c0b90b9e4d2c89083dc8637001c2b082f112063c54157867711fd0836077890f1246244c2bd80070b9e1a940808a0f025e04a447d830d06ea075c35e85610ce2247434385031a36217c3fc84e90cde3f241358233205223dc0d0c1ed0c7903be4918913000e03bc0d086c3122e12c4174820d05e10ba64898007025e240c349901d04ff3f8c16d8f3281df248c48986a50d7a464c01c81d712060dc4549885d10be21343ab81d71206247c27f84bb0d020d3c29782cf117a035c0778f4711250686003891309fe248c37b857b0d4a1adc2b0836b04fe24743438d1b10ba217c43191010fde1c6c28488ff034214ac44941a1897602e41ad80d701de22f436881e5067e156440581a10992123c03683bb089509fe49180070d6e1584489803905d21a4c13f890285d319cc47f80070d6e158448982e9025e240c1578f15203a23b42708893201a0c5618d83fd16ad0ba600386b70ac200e413fc2f105da283c1cf83a311f61b4412b823311ed094e30b808104b1094633784e883ab14d41bb860a837b24ec4e4895b2292262a0c1c8192502188c3108a0a82ff11bc1d9416b8cde3ffa0a8c6fd0df62812052c3eb014a087410a8fca814b037c6b0401d803a1854052412d8212069a083c38906f61af2076cd050cd233e206fc3270515029636892930cf2037c0768151248e1a74052840d0d821af488f83a3003a0d5c0de40ff8932126c24a8c3c814b4a4c3688679003a029406b845281d3162c1be818103b9029607680df02a2491c05280e92772163c97140e9814a1b4433c80df0d3a054463b8482814b1b4433c9293062a00741ab80df0d3a03b41ca81070c6e07540a8924706f2176430286a5073203a424785b9084a10dc97186b902fe029407f91710756214c417854d199a0a0c3278b53162a1a4c5a240ff8da219e406f869d01da0e540839293062a00741ab863703aa054492380e9084a16e497183990c0a060a052c6d10cf2037c34e80ed072a041c9498315003a0d5c0ea8151248e0e1405292e306f231dc1cb80ff047e1814128816b025a060e2d781590a9905ae7f88fdb02d6393a096c0a5025a39cc826906304e2116c57f412d814a04b48398e9108b2198a096c033025a39f422b805f148a28b459c8b0d03062bfa128c5bd1c0e37246f78d95025b09c422e8afe81d31b4433c9293062a00741ab80df0d3a03b41ca81070c6e07541cc81510ba2491c1bc85ef072e03fc30286a5076615bc1de827f0b1215140bf80e9241a015c221806d04a609441b1812d0e460ba43dd412d8b7a1be41a540e9803a1b4413f817f01da037c1ca86790d3a0ecc2a285490b1214a40a883bd0ade4a4c18a8357020e18dc0ea83990df2174492383790bde31dc1cb80ff047e18143528463045a110c036825304a216f41b180e9025a0d2e8b883ab0aae1eec429884d0f5220bc8d783a5146504b66c08d6b1a9622446b840e98696040409684650e4e0ba407444658b7a45c41d587bb10a61ea441791af007e28ca1a5c5bd014a2d5c1a588a709f61eec17485a300821ea2231c01d0da219e49498453862a4d2213fc6d10cf2037c34e80ed072a4a4c18a801d02a20ecc2e885ef277209fc37782511e9e1b4433c80df0d3a03b41ca8107252600741ab889e877b491c37f858b2771075625482a300fe03241d9833703aa029a1ccd2930da219e418a801d0c6e037c07681510ba2491c1bc85ef0d3a0e54083839701fe181423183bd076615bc1cc43bd8c0a1b4433c80df0d3a03b41ca8107252600741cb80ff02a217442f78315248e0de431b846318ee176424785b9084a4b8c1c286b9014a0ef46308c1518522ec4632810f0d26370a1dec295077a193c41987b108a61884045839b1c9a085471e4463987e307c6038a670306314a1ccc0df0da219e407681510ba217bc34e8395020e4a4c00e839701fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae41a3867b0d9600e442588570ede477c0e1828304c20214077c3371d7a25c2024c10b0cd2012206ec97b0d0e25da039c2f1133225f4003862d114603ec06e8e9a8093042c024807301de001c094812f061a075c176839f07461af426f86d12032095c7c482490d1a2582077c4df09ca3c32039c049021603bc03982f1028e09440d083150c5a09fe3338f0c84a31a1c34589a68343283434989a2828f3c24271900480e7001c507812f02520c340eb82ed0d7a1b0c1cf83a30a520cbc7c380730da2402412b8249128501ce7df80b90b9e09ac134900b1ca6190c240846f089a11e41d990030286051c035841d1d82241c6a84049821603bc00385cf009201cc507812f025225c418681d70d7a1b0c4d7832f1f7e08cc13589550342402a039c9fb0172001c2e782f113361a2412889f507b60f7403980390a4234fc38185e90d7619c47b589f307fa11ec33989e304f6442c4c38971115e03ec30f810501ba3a82128cf0905c63efa039c5cf07b614841a540498216001c0248073141e04bc0948971061a075c17689af073e0e8c119895504ae10cc12a407385e201cc4cd40f181ae19c433a80f113ee261c46f82f7068e1e9c29740738d1e27ea024c9fb0216001c0248073025207560a181538a3e14941ad867e8093054c02489fb021603bc29a86a512e207541bb8e4104d616ac43187770386040417182f283ab03bc085804912e20f2405c8007011a021c4ea88810502128c1d985870d761b0c19a85cf0c7a27ec05c82f113361a244fa80390d4634fc33886db00df0f1c22040498092021407789fb06ee042c29a86a500ce4c9c3b887750eee1ebc38e88630dce186c0ea8a0f05e2266c34489f500de09e41bd8107135e19cc195833b130d01be14e8299053e22044aa89f300de455a0eac0ef13f60ddc29a86a5010a4c9c3bb88630dce186c05c80a7013e25c4251861f076627cc2c382ab2422184435d4049809202e40038153014e027c22684a323920ecc01980310b0e3bf419a86c282a727ec0858a0f00e70bc4347899a8093042c4fd80ef017207541d9804913aa12042c386bb0d860d54039809f12e2054c12889f30da24842128c61f0cce406a0a9c3ad05460aac15381d712aa27cc49b899b0c3e07d41008f8080e7021404d837b11020cc4090827902b2255414f932700e627cc3ba871d22ad012608581d513f603bc2e7844d014e0284507829d05e2266c34489f500721a8c1288153009234fc45792d713e6041430e8f1282a700e44cd80b90766270c22091a5078e08b405b807f0cea054c1138987115e04144d642518b9e1b444d8810704f107561bc844d021b12a4050410b81de14d405c80070d4a04347e481d5025e3c5447682510216043c16a88af13f643d442f871b04fe0dac80682e100ce06cc72f82e9202a05141d9837506f312744ea43758b9e113422b80a120520dc6257863a85d302e417491c9089a1084050854508290ba67c8801f002e40042168dd885c304347e480ef04a2001c0ea812f1e2a043c16a88ed115e14d435289fb21ea217c38d827f06d64034431877710ba1ff47af9327203a0b844f18375202a12d485942e183aa0434003812f1e2a23b40778251021e22bc29a86a513f643d44318777264e02147e4826912e244d416a885f0e3609fc0a9827b0c363d7c17081e301e603c44c3818511be0d1466682830f6509fe2e784fd0a3e148c29283db078e270c4fa900d20020f9434c4251821a001c0ea812f1e2a03bc2e7899b0c5a4074270900d07b6148c1b5420da01a138480e41d5821a3f2407780070d4a0bc40808a0f02520c340eb82ed0d7a1b0c1b181d502b2019c1b8815b000e04a4197900d141e04047c88fc90a6a083487a88630eee070c13489fd118a3574874856c841b001c0948a0f1f9225ec478826b04d215b481488471cbe050c2378c7e83ab001c1788129061a0bb41cf836303ae040429a8f5f03aa06fc0c289bb0ee207443d7899106760caa086c0ef000e0834128827f066a0c7c29a86a505e20ba44d389991336043431690f510c61ddc1bc9327070a1384258899f065e2b747ea432f8b9e0cba1c2cadd1fc50de629a86a505e2269c1bb899b05d218b4086831f03c602e42e7815900ce06cc3378fe31f5a3a1484a909b20fe097c1308643063611e4240897d0a9a0d3c9fe899f02ba232a13fc00704fd0dd635284170a9627c42a885408577051479542b3821e0c944d74251800e094413fc2d1025e19bc13f42518d8614a435e86c5000e083407786a50cde4e7c7d6801d20fa09241ba8f7104a206142a4906b057642e41598a2486eb0c944c989bb05e20ddc0808a0f06e90cbe1ed852306950aee00b801f0022006c19781a31a2e0aec768432f99e6378c15dc3c70806331a128c6c30a9619bc7b8420d81de14d400386a5041a0aec35e8251025e269c4cd90f510be1c6c4c9866d0c5a03cc4be86711346140c967425185761af407780070d4a0bc40808a0f02520c34176867106c60e7c1d18251065e0dd619283719376259c13582690a9d0cbe7c183250da23fbc12b82491291094629a81d5037e27ec50687730a061fe412842bb800e0cd418f820d01de14d40f186a505e2269c4cd86f706ee43d443188650eee0ba4086862d01e625f41b8932715ba02147c18f5105760af419791df0506) (ReplayFast.packedGroup 6 0x39b20dbc073000e04a4097807b009202e42e785231bd60ecc65985890dde1bac827818d014e06dc481899712ca02342d882d303861f142728e6c8387051473e41b7815a043c486930305b60b7c9cb815d89c23f52056c8e3043627b2039c0490172173c0ae807307b60fe46f5407385660124094815d0bb201ec0a38007025e173c03986030bfa0aa40db81c30a0602b20e1c1b7056605742e780730bfa0124094807b028e001c097827f0386238a13fc12900f6051c003812f01ce3c520e1c2dd1e4a14c4935862f12ee09ac79c40ad841e1a2c17e8f151e0a3bec792869905ae00cc41c876f015a224c454857d0796070c13f806304d21c32056c69910861d6c41c80ad02760afc01a828d044e0c4447f41b78252228c15989a3060e01ec28289030afa01cc4ca815d0b9e180c2fe82a90092051c003812f11c60b4c2db82e1132e49ac31789650dea122c1b983a1010a089c0e18035036e1dca170c3cb264a3c7a169c0b9076632cc16940738566012405c80730d6616241d9851b0cf101ce03d8129028e01240ae8007025e238c15985d9017201cc82784210a361004204926b05c20ba44018315096222c44ff897305f61a2c1008f1505ce3bea18ac9eb0d5622b434582fd042a3c54173c0ad15f63c72170c8e312060b844cf407391c602e42e789ed01ce0b74481899f05ce32cc935859324a218bc242851b081217fc04f807306220bce153822685d33ccc16e8f0c85cf238c05c890305a60ecc28d840108120b864cc807309620ae477b8f1f1e32349c00f8e9285a7265c48186ef0dd606344b280a7011a09ac71042b3809204a40ae807b028e001c09780b90b9e1a746f583b30b12413c47182bb0cd2039a0c6c27904f60a74050415d80f604a40ae8039028e001c09785cf0e061a8c1ed851d11c60f1c9b9822b02b606344978d191a410636115815b1256225c497880305ba1e741f38f1c82bb01ec0948147000e04bc0ae818d045624ac479893d06de140c34582fd1a563c1477d8c31051b15f43b787f7038613ac031826913f90636094807b028e001c0978f6f0252001c097807b028e06344f6427f83864c4c044889d24d622aa0c6c03502ba04a403d8147000e04bc024827f051a039c16e89031146268c495857d0a0a0c1c5a4804b23520632146c0b90b9e0fec6f5427f8252057413f807b028e001c09780490b9e0f6c02a8051054e08a418880e705ba240c45189a3132a25f415f88130bb62684a0286310c5e25940538997011a20c213fc0350b9e01ec0a38007025e012477d8ef305ba240c45189a3125615f4282830716921d4c3b7818d00960f6c8ca8ef6831b240c43c931312ca0e24935829b014209da0aec12900f6051c003812f0092083c0ad804f00aa05740c68efb1de63be416e89a30bba268415592f30c5e18c44b280a704d238520c6c007025e051c0ad8035042e084c79a8f0f05ba240c45189a30a0a0f4c5a4415d800e04a4097807b009202e42e7815d1bd6238a0aec3fb11c5056e2cf815d02b5051e31688ed112504a60038147061a04a4178415d842a166a0adc59f1de2086477c41479726012203dc049000e01ec09ac12f187204a2085c5cf0c0612ac96140f181e2086410e8e2e81e709a41368fe881e338e410a8e4a81df03c40778e4081e309a41368fc681df09ac72e407b81de26bc178899b056a1a94077807b13ea012407986b301e209fc78a40f1935e27dc1a082f11336244c08288af0a4a0c8c06b810b01e2278c340855705de1b2c46f885502b61bca085c91305e2266c08288af135e001c16d82df055e0acc7a8898705de0612079c2f1133626bc489800713e20634085813502b901ee178899b01de26bc4898049000e01ec07986b313e20634085813582d24d7a079c6950cf6244c178899b020a22bc34a80f30cf101ee34a807b01de26bc4898049000e05743598147051a098c0c2813511bd0a3634a867a828f0bc44cd89af1226001c157898704c6061446f815b028d098e1ac916d059d0576178899b135e244c00389f1031a042c0b481479dd20b74777407b922603bc4d7836903c601242e783a1075a0e9c17a803913ea05744578147130e0c24188899b11da24dc1408263067e0cf41a088df12aa27dc12a807b03da013c2ff81a685030a1c14a89710eb227ca131c5110df6477c1ea8845006a2d340d3414785e20ae401c80ef135e01240a3899a82bb00e407789af00920c34189899b130e051e157810b0d6619ea085c9af1226001c4f8818d02d23d7c77582e31e9103be085891300920dfc35c89f102ba15dc35a89f70aa61a940a389f500720bac4cd88ed06de22bc1318987068e0bdc0774263800e0d3c0e88a18828f042c489804906fe1ae44f8815d0aee1ad44fb85530d4a0bc44cd88ed06de0bf4457814701de0ce41a3834d130e074446f40ef8df2078c365884b10ae1dbc8ef81c10506021413180ee828f1be40f18313062e261c49b83470d96212c42b876f23be0704143828d010a25c40c989548217244c024837f0d7227c40ae86b513ee154c35282f113360dbc08581470a7d05760ac815d06620d4c46f414786de15dc2a986a5037e1dc43b9884d0f561b2c1c8866705cd042e35c89f106fe1ad4352836f0cde3c04169857713ee154c0858987069e0cc40ac866f0a7d042e4fb86f903c6)) (q (ReplayFast.packedGroup 6 0x281444282fd0d160a24935827713b20a6c49d82b3094a2722159c503079600fc2f0915e8513173c144429d8bc23faa026c2950b8a1a8c2e7804d0512221c9358277053624f425289cb0a62014c2ef803f1ad10a562e784a3284a18fa026c5c50d46173c02685dd094a14f4114829b0513127431f404d85da186c247804d10f24c6c416871b05120c04182897d125608ac114813f02c90a26281869a809b140c17e868b1d163fac34c8269108220bc98d864d10ea0a0c13b404782a2001c024838d0256186c4cd89f513e60bf41448937045608a4150813f009a011c141829b12aa05944e1888112e2261c2ed81e926360db41a190fc85130bf44f9861b091e173c2ee82950c9a0a2431f8971093e128c10089c3110200fc38042899056213441a8049260a0e2c13b8193053a25544408289135e06561b281948513012435286b502ee27dc46f8607075d06962e286a300920e2c17685b92736186c2e7934b091e021423780c104520cdc19c8147262e025c0d2899b13ea24dc4f9888105fa0a042ee82bb03d20b4a0d2c289034a268c50288870d220aca169d0ff07360b640ab42b38566177c25289ca859b0b5c9b341a5891e0b4c0d28997059a2762169c30510f2221434585dd052a33547f591652045069624784a5034a265416689c8834b0a4c1e581a4859b1a2c15dc5dd05673fac7da828d842a0e6a144c92b127a24cc34584a5125e14f41e5905e82ab27d449b89f31102056c2ee80350735051e23785cf014612bc31f40c188de09d406080a2825301240ac838b05da1a941d48339065a08a4094899b135e27d449b82fd06ca1bec140814705c60b7c1958cad23e5051e09a939f1f9104d616d8f91042e408a094c10102ba0434893820d05b6268c4c9892b0df6140c1828321042e084434c8c992285043608087c509ca039c7cc9051042e24aa062c9f3110227dc98d88df1bb620aa039c3390bb2173c3008227006a014419180d7059a01cc03d8a070736222203dc52f0ab6130a039c8cf1192232c35482af201901262e7804900f601cc2e2934b025204d4062803905e21a8c4f6814716ae00d408684070c02011c0aa838924d6087a0aac27f02aa127418c421f8536089c7168276837f0a6c13c4089811223ec045886c811302340448874836f24bc3ff8932830b00e40c2410d895e00e40869175224906162fb912482ab055447d890910da246c24e890d0c420f2c0458e7082ab043c4b289a1132a21e404381550e6e1f8c0c2849d132d06163108174821b12bc2558052818b04340c281350252173c039934b0b8a01ec02482f1028e031418b910b006a013402381b7021e265443c81bf094245e44cb41bf932a268c2e785fd134208a42ed829b1fd63a2c1348964836f05142e78903123a242417e81b70bfa246c2ed82891fd506de24784a1224a24342ec83cb22bd0316178810b036e06fc01a80c51206247417e8503051a23ec1008287043e3fac48d85e109562422146c2fd071209ec13b86310506246c2ee821f05130b6c81140c5806a042c08789a30a060a340628965071209ec13b926b0c3618c414e8997134221e42ee80890735031618280350b72097c14382890672031437a83a325e626842ee821f04d23a2a062c5cf0dda0cdc32b80c50c7e127c0294289850e0dcc18286fb03c6123c38391df0e3a2114144913910f212bc4d0428d875a0e9c1899135051906fe17881b70216171488583ad074e0c4c89a81bf021e0a364b2897d051a251c0f98f8304d238fa146c255086e095a0dfc90311f611f41008f83043a3faa086c0730b72012413f83890dea11bc08641b79256043c4794185826a04a403985b90092173c0c28fc504fe0e2437a846f0c6202842fe80bf1e6a056c115853c830b04d40948073009206141c4827b04ee18e414d829d1df63c14711810b1e6a085c4798933011221c20c2c1b7026a04a42e780732696171403d800705e23c5477d8f251e0a388c146806312ca259c47d897706de0bf415783250afa140c4fe89631dde06fc0c2877305de1d5c09d889c851b3c141348e2284ff027c25180a6836f01ec0db8135025212dc79941b780921ae40399343026a04a42e7934b093a12a44eb80a112a104d60248007026905162818501139504a60248007026a0bc42e78073269601ec024815d01ce240c0a2812909be06dc4cb810d1c3609a4044896510f20e24a1241b785e249ac2518965013e09a470d412982ba0bc478f8129132a0f2c4cb926b0946259404f82691c3d04a64818fc5095a127c0948e1e828b173c039934b00f61f142d4412990f202244cb407380f6001c2e78129025e01cc0db83db028a14940ae821b01ce1a144d1421b8b9e0f6c0ae89ed0c1a147c1e3852509c2407481e82db132a0f9c6bc867f029a0d6a0aec8e304363f542708fe2828b173c0db83db000e04a4097807b009202e41d98cb30b121bbc375904f031a029c0a288e302ba086e27184e51fa105760ae89d2828b02e40248cb307661bbc375818d014e162482780070b9e06dc1ed8129025e01ec10d82bb028a274c270904c8437001c02480b91966173c0db83db025204bc03d80e71206086c4cb40e785ba0b8c073421b8172012465983b30dde1bac0c680a70b12413c00385cf036e0f6c094812f00f64c0c16e899512ca0b4c1e5808d0f8a) (ReplayFast.packedGroup 6 0x9642e7860100a60acc6df8cef042a371a1b5cdc10492380a17ec17902ee1b0a170c0390b9e171431e863b08de0e1c24f8277053619f2059c03b0b9e02cc24e863a8167129405942519f6e3fbc702906101bb085c1ba40b3809200ec2e780b302fa06841708251093a060c18192c3070e09e41d683a9024209ec9a585c500a6442c8e683310d860bf4041836b06f214f406e8a0d0c3a28121bcd05f1fd63ed46bf8e01042a0dd61238fc286d7020c46b887f137a276c4ec894f00ea176c700436992c2256c30f894284a30da424e825086d33fc47dd83032586420c10b84a50a79094605185cf26963a448318ff104d225c44b583cb094a25a20d0c251034227d21add0291f76418c7738341857e4f52170c4a30682060c1ad831705c10d6e25685cf0bfa0d2c19d936e8697173c2fe834a816712a4059434d830605141a5c941127a24dc29e868721050d061c39208828b104c0a2433f800e04ac2e785fd127a225c29e825114023cd20a2c6131f6502ce2e7803b0b72012400380b3067e04ac1a08051080e127c31d8303028a077c1d083a304510d062dc85cf045617f424f863b060605140ef83a10746089a128c25113f61a244cd433f87064e82181c387037d02ce25286c900760c0c059833b81ba28142ef89ca81bb17742f089c8816700ec3648303097a4b0c6bf80b3115e22ec34388b4816734e46a382110b9e4d2c6b4803b1afe44f42478049067628144fa8887134613941c182ed01661b7413480dc867735fc01d833b111a1a1c440433b9a8e35fc89e848f00920cec4f9899b07060bc417681010dba4c5413489708677173c9a58d6909be35ca181d2c3128224f44388937112e14f44978687007a35fa0cacd3b1afa35220a2c5cf0146127c2fe819481670c0c14980b3262a1cec4fa8757028a04ea162c0410589011e45788a9008e226219ac4a5045a1112196c00706590cbe4dc894a865b1acc35a818a8657230c4a280d911310c861248dbc862b139c12382491b410c1643c82af10f50c063378d7285fb16e405c849d014609e41d481ad084e15320d4c17903510bbe82d83e71af50b4e12c82d313b90b9e439803d11310b86153843885b3230c3548b8685a727dc4af8047139901ee1a6807a858b17841f582bb849235ea159c937124a24cc023892e852b0d5c33d41e1853e09e201dc049071616e49cd815500750506003814102560c2407d403f938600fc49b41a982ee1b020d2c317032b01441154155895e0a5201dc4a70075042e440887310fe21f4023c3cb170d00ee023803905ea0e9c1d685b900924e6c30d85cf2696123c003810b0da2095c01d8881110a221c43985030522040c2ee887106160c5c43c812b10ce04b608480ac8077011c1d383ad02161b4412b804903c200e40a882f50b724e6c30d85c50b9e00ec2ec919b0bfa0c2c18b831107fe06a49bc80d7025a27cc4d78955133605544c3412d8a061a6c4208843105e1d6c98d89a11e8e22ca01dc047074e0eb412b8007007216e4024939b0c360e2c2e7934b025a00ec1848313062204ac364838d010a043201dc61b074e0eb412b812d03d200e40a882f5007606a428181a5032a26844da895b13161a2c19d8365051e4dc20cac12d05ea00e40d4850302a2123c14b82b30d161a5c4208845105e19342ed82bb128a06544bf42bb852e07a415d894906760d948ef42bb82aa12944d442b392560c5c11584a500a106a60a889a3140a26dc4ae8155131906960d289a1136a256c4c582af0d1607cc7c8403b874e0eb412b803906160c3436481a9140a24ec4ad898b116607cc01d82b283530bc4080830d06160e9c1d6825700720bd430d8297057606944c6895d03e606a20d2c5030bba069434d42bb80720eb424785cf127a225c15d9315093a02148b941a986160c3436480390c3606a449e889705660aee01e84a5125d0ace3428d3c835306a445a803b25a2057a0d4c5030bba34b40d2d2b1263504b60f4803902a20bd424789f513e626bc4aa8297067a04b44c3815513360c2c18689370d9222bc2ee81f3007634e20aac33d052e07a4157818907e220bc3d285a504920b12096c03913ea0bd41848311133624dc1b285dd21fd042e02380390b7201249cd861b0b9e4d2c003867b06120c4c188812b0d92042c1c6808500e604344cd8155126e22bc01d847c821b001c09580c5127a24ac44b868b021227b2062c15d02b6043409a89a305762682039c0070256220443c8871025a219a023c5b900924e6c30d838b000e1a9417680470caa0a540398119260a0d74042846f01820cdc36a85d90b9e4d2c24780b9094a18041138035027e031441e81a906b20d4c03681a5073602bc4f989d913921cdc3f18174834b18644408879110a222443f887b10fa21cc43b83cb0c0e0abc80440c5818a0694442886b111221fc43e86fd03ca156c29785790a0249fa0d2c39b11ce281c4ec89c90ab614bc37c863480e716e4024939b008e0e2c32a82950bb20bb430d85cf26961a940ac849d094a1de431f86010536089c19b8ccd19a209dc02883390daa05e404281c5018a0574039832301ce035c0d242958b9e128c14a80970c7d0a2600381e10d66062a0d2c8cb00f62692026c3651ee5011e253800700920e2c17681a5071a04ac2e286a30b724e6c2e7934b091e011c14a804d1342))) (q (q (ReplayFast.packedGroup 6 0x31623c8c32815b01242cb83a10b9e00e418586f5000e04ac1c6901f010a186c188808b05ea0e9c8e9822b034a4ad404c80970ace02b445788b51152226445088ab1146227437d868b079605d41a1836d050a33243ea40ad874e00e402485970742173c18586f50116474c0d2800702560e3411592b50ace025c04c803b01720ecc27e901f010a186c188815905ea1a940f380ad02ba03144d18995128e25944be89970df605d41a182850fd2099c8ef40c58092165c01d80b907661a8408440ad83ce00d4188830b00720bd41d3800713ea266c4c3895512e21bec1a1836d050a0e74026875b135e04f441f80d911bd022e1d683a1007601240038195015a197c0458597262e18bc062830b02560d741c68c332832028a084c5cf07ba057407381091e4a3bec78a834117e9022e1d3803b009202e417082fd01164924350832f0765031601d8039075a02b489585cf0c06197c0ca80490172165c31783b30a364b140628c33088103161d380b90356050408c40ad832a0e9c1d08049000e02b418580c505fa4924197835c818b00e4188867f000e0c2c09583a70076012405c85cf0b2e0e341d986a10a3606bc2fe92b5045502b60ca83a7075a095c1d0803b009202e4003811b06120b2c09581ab05fa05dc2cb86f5071a0ecc80f84fd018a225c4958937140202b2062c597074200e437a815105ea256402789f5115e266c4d7895502ce1a6c0f3833d06ca450a027c00702560e34042901f0c364b0c0de8dc5009e031403941bd810a407c30d85cf258618fc04b804f021a01ca0b3c9f50bba27ca08dc039258606541d383ad04ae173c33d867f037a0f74193805505160cec4ac803905ea08841a581670d3627cc4e489d91166210402084910fa6046a1a5c5030a1a270a110c5cf07ba27d44e588b50a6201046b4416782ce26f44c1894f0cd607cc110416785ea1a6c420882f0fa60eb41d0849302ce040c30d827912d225c444e804102350a2e01c82f5112e24cc492893d127614f424982910a220a2c08143278076012405c851b08160ecc26b859701150a2e1d683a10c36188413c8926837b00e433f92c3032a0e9c1d682570076012405c85cf0b2a0ecc26884fd0d424c2428d81af00aa0d2c03681bd04a2225c49289290a7a24bc4388291007a2d0c14582bf1aad094602a92c3097a057c18092c30c260c9c2e04195874e0eb412b80390076012405c836b04a20c240ca8595076619fc268851b0696020c22543699166226430388b6869702649aa419584a20c241b583a7007200ec02480b9032a492433d867f065e0ecc268851b00aa0d2c359834d884211021a5c3ad0072173c301912b07ba0e8497f827906990cbe2c585970d850386070853b11590656024803904a20c241d683a105e2071413b832f007602e4024803904a20da41d98c330b9e0f74003830901ee0dac1d686430cbe19fc26892c30306146c0ca805508260d2a1b4c1c905e109461b58039074e0eb41d0803b0092001c2e7812b063a09442ca858b0b2e1b0c0d08331039a0b2c13b92e706f109461d0803b009202e4003835d04a230cc1b484d108810da6003812b074201240ef8369012e0d74128803b06d600e42e783ad01f219e414481a10c860de64f6865f03064b0c84190291fe23eec64a8ee686d301241d0800706ba0944619803b01720e9c1d682570106111a128c00702560e8402481df01320e9c1d68257010600ec05c803904a219e4268844a84a30dac01c831d000e04ac1d0804903be026402783a7075a095c041809d089a0d7401d80b907660a2433b81a10a4e0f7c22583a7075a095c01c85cf258a497c895863d06f209447c18fa11a7a3eec7db802504d60f32128c5cf0c7a0e141b4824904a10e1670390631fe2005c02e936086f30de4841436b87420124003830b02560dac1c2859523090e161d383ad009200ec003831101ee0c2c01c83a10172173c1c2858b0b2e108436184410662073433f8277078a4b9c32f8374870b012401d8007062203dc1b58385061604ac1d080b907660d740ef8c33016e1104115839589a210021c8c98712fa039c0ae43858b9e00e41858311075a0e8406680c9044a012c04b8099225618fc3c983758b9e18fc1ed81a103060d6a1b5c00706220c2c09583a7075a095c01d804901060dac2ca80390172112c268867e86d70e9c1d6825701060e8401d80490172111c2108c330a8a076a197c2890cf500ee253803a85c30e9c1d086bd0d760604198403b895200ea023c047115506567c08f9f1f4a3e5c7d58eb5006601ac8f640b3882606547c082191f6500ee05980390b8a34a401d408b85fa15b201dc0490076022c085d0af0c2e1af435d837d03024eea045c4a5093a012401d80b305c200e42e7934b0116109c0858083047e0acc18181210c02060c05180f28607336415086bd06be0cda079ce8920da417422c80f3199d0ace1cf92348217127401d85b9009202e417e810b014607741be912c8217012401d82fd01660b842dc80b9070e09e41d492492259022e2528049007602cc17080390b9e171404583030cf9022e02485cf269600ec05982e1093a12941598259021616e405c80a3011601d416c82fd035a0e7c0ee408b830625844aa895b129e252c4a1857b052e26e404587ac856709641598303030637b41b5832e8567) (ReplayFast.packedGroup 6 0x19e2073c047006e01240858099010600ec05c804f0766039c28e83c7026b0074225410b806e013c01d8007090a152c74a40e78092057401f93e3034204d40a980470106014408582cf01ce06540b38efb1e2a28ec751416782ce05f20cac88f113201d4433417d9f4e35e20b3c13321d9039e0738dab19e604cc6d1415d807602e40278049008e00dc1c5832d071a371437a8083018a18bc30c844682a7011c01d80b9009e0ecc00384d2826b011c01d80b9009e0ecc01f80490a4a147c9f1811d0ed204b409e832d0cf104b629285cf0ec6180c10d89f51336270c49b81a70bc204d47f5411d807602e402781530765011e01d80b9009e0ecc01f804900de011c292851f03a219fa023c04905fa047401d80b9009e0ecc023851b0a42012417e838b007e01bc19b828302ee05e401b81c50132027417586f5203e18bc0b3815102f605740968955135e08cc4b8415d9336251c4c989651342267c43c8999067a0d9c2b88551093617b2073c8af1146039c0ae412983d204a2023c04905fa0e2c01f806f066e06a401b803b0172013c1d9811d0132014402385270ce605f2023c38b0b9e147437a862f0bfa08ac023417d80920e2c01d80b9009e0ecc003852701f606bc95a817d0c5e1bd20bec049071600fc19b803b0172013c1d980470d3a08aa094c1e710cd047601f8049000e0e349f1812a808f026404e82ac806f00ec05c804f076600dc28e801d008d01be1b081a8808f30cc01d80b9009e0ecc01b85210a3a01ba021c2a30532028a01bc049006e072c01f8c330076010c02382fd02160cdc90c86d3256d042e36a916a808f010c2e78049006e072c01f83dd007602e402783b309fa1a9437a811d199a0cdc66883390daa05e433d86790a3e146c0858229044e176496085fd256a011c16c82d3262e156c0b383070b39042e01d804f009200dc0e5803f0b9e071437a811d066e1b5433c84d101720ecc28d851f07ba0154301812902b606dc49b4043809200dc0e5803f009e010c37a811d066e0d7c14a40438b9e012401b81cb007e0714175808507ba0684181817502a218ec2ff810b02420964051818300da02dc7f890631e723eec66d907f2106010c6c0417583da0a9466686bc81cf039c6d582db1bb1059e4bb89b70466257208ec5cf04ea48aa01bc03b0172013c1d98049006e0e340b3811d0295059e0248037071a0e2c01f800702370bb4095408b81c244a445040378116012417e803b0172013c1d9803f27c6052c0ef8a9706c60e7c1d183870d7a059c01b8677007602e402783b30a3614742e7864300920bf45ff811b06e900de05c83b3000e03e416780370a4219fa01bc00701f2173c32183dd01720ecc293835b006e060a0b3c4fd0a46147c10d89c313c6237c4fd89d512e207942ac84910afe188c89f414b800e05260ea812a8117012417e803b0172013c1d9803f0116060435e93e301720ecc09e85cf07ba001c09581a103be19cc28e874b07460e1c1c8864301c205240c18ebb1d421f147704149817200da09ec52502fa0682045c00703163a540eb812b0a4a0682027c03f0076012405c80070b9e16542c58597065e0f7421086bb063e0df41aa833102ee16ec0e681c905d6013c0d086730ce21b441c880fd064603840458d3f00dd022e2e7863b04f6060c75d8e111d920b7450f404f8b9e013c31d827b03060432027c0b9055607b40418611088d00fe01d80490172173c1d083ad007200fc1868313009e022c29183b30b2a165c0e68c33034209dc973810d0306046e047865e821b3fc40e990728117013c01f831706260c3401c83ad074200ec02480b90b9e180c045810d029e052c1d985950b2e073413b837525ce1982086c039062e173c3018313061a0eb41d080b9021a0ecc28f867e821b173c2ca8597039a068413b92e70cc2060c2098fba8117173c1ed804f007200fc1868317075a0e8401d8049017224ac49e89370d16022c1d98595039a0724619893304ee05740e1895125ce0b6c983408b862e24dc186892b007224f434581490435013e01f83a7074200ec02480b924920cbc1d9814903b500fe01c83a707420124003808b007e4924197804f06b903fe25e88710652225a056c669206100fe045803b009202e401f86d1003a0b8428d8597076500fe0458039000e00fc027812a807f00e4045803f009f0c24047403f807602e4024811b0b2e0ecc27e838d007202b42e7860300aa05640458605075a1a9408686d10352013c01f80ff019a01b409e814191824acc49f413d80720bd4161815b08fa055c09982df116a223c42788b6809f022c05680390da2012408d838d0b2e0e842e786f50c36021430180550c0a0e9c1d6804e821b012408d838d0b2e0e842e780390dea186c056831d007602e41d98527097613f4042860300aa022c30283a7075a1a9426680f505120434027cdc50c5e01cc30c825500da06ec4f9804f127504362e7860300aa0f6c07f810d112e24dc497893314021ffa086c15b08fa055c16f939705b63fac7e78f831faa47bc8ad40ff934626544cd88cb132e269437d86e4807f165c1d085cf00721bd430d80850c0601541ed83ad014601cc98b810d01fe24dc140816713e600fc36e411b8116046c02440ad81160124056811b8da20b82056c08b0076012405c8597076602b4084c51b0039)) (q (ReplayFast.packedGroup 6 0x4cfc05184cf1e7901d645488670932223c028812900ea02740968897097a0be4095412d8172001c18880e7044e059433a8e68813b219c4478075051e08fc454849900a204a400380f7114204b425e8897013a089c1d083a70072077492488b5010a229437d80b10e3a062204ec3a9053649240bd404781fa014401f800702b2011c01c804f01ee02744518867111e228417b8345029208fc1478075025a12f444b8185044e08ac14d88b30bb2227437e836d153e1abc024867106d1052604e80471132052412c86d1256d027607e8047009e00dc01f809d02924adc01b851702b200fc2c886710da2353412c84f5128e2514461895302020bec1a28764829300dc2c8851701fa04f61c5813b8dea2964501404f806e145c01c8591009e19cc16792b7073e1bd408bca5909e102762c880b90a2e0ecc247803900a204a408b898112fa232443b809d05f601d4095cc6d0275045e01c815900a2045c09588d300ea21f2095c5910172145c1d9849d094e0bfc00380f7091e04a40be850f025600f4356816682570d0c0ac886b110a21fc06c86fd032e0c140c088830aaa15cc5e4819c822f0d0c17f800701ee0144095817d025a010401e887110d6089c06c8283022d04b60b38ce5057e338a095c34305fe2654469887d01b20a3c08bcc79032e366416b8a9e808f03f4028803f000e045c095813d01ce08ac15483a70622176412a80f70296011c4e588a9132a234c43e898100ea03640cb81491b31011e01f80fd022e04ac09e805101ce0c4411585d905520e9c12a814b008e22d444388eb025a26341478d44808f00fc07e80510d4a056408b812b027a039c17a83110456176415483a704aa052c0be800701ee04a437d850d02ea066c433819511420a3c02688a5030222c42ba88bb065a011a0cdc03d10d621dc06c8197029236641238ea8832f366c1238eaa82fb228c43c88cb12fa03642e1417582ea059c28686fb0252054c433888f093204ea0bacd31048e339a0b3cd33048e33a20a9c2db05ba3a9a0a5c00701ee01444a3895d12960cac44c82e71a1a343c0a4c2db102504f60288129127a24ac497889710e2230437d8307007a126409d8431124904ee1a4828f00ea02d467382cd19d104ae08b80fd00a2173c10784bd0c06445c095812d0bc2234c43e80750862252a096c88711d601d4218895c825703f402885cf041e180c25e9117022e00fc69c8247025610c44a3412b81fa01442e7820f0c0612f489e411781fa014401f80370362136c2e785fd023a181409284bd0676057c6a38d39042604ac09691af022e20b445a88a30e360b740cb412d807e44f44ca41178a1e46bc08b883310f21d6c16d813a825700fc89e89a0822f143c8d788330e7e1d6c67b813b04d2045a092c0510b9e17f4115892b125e225c438853d127600f48978d471aae20cc16d875b1b65047602885cf0bfa08ac12c811d125e225c49288710a7a230401e807519dd047612c85cf0bfa014425e815f222e0cec6bd824d128e34e4126805d002e431a07ec0370b2202e428a80e1894a0eca045c67701f101ce70386671bf1013e00386750ce606a407c404981c2022c4644047916e4acc447403f806e0494178403b8b9e11b41ec40378172012401d803f009e0ecc01b852527c6011a01bc037007602e402783b3007e01249f1811d025a011c0a1814d023203f2023c047006e013c02480b9000e0e3c0958072825b011c01b803b0172013c1d98049000e148c964838f00e70464873807308f244b208ec049007e011c9f18037007602e402783b3000e047409686d524920b3c33f851f071e04ac23c8119225904b600386790cf6147c167839f06b904760a580738b9e046441d81da808f012401f804f007602e41d98073008d046e003833106a60d3c07b410b8b42057a073c5cf044e08ac15485fc813b00d4020803d12520bcc43b4073800e4f8c0a44047806e00ec02780490232439c35e86c3008e270408c81db07060e1c1d181d901720ecc3da8d371a3a060c03986b1000e04f40d0851d0ce603e4039813d03420e4428e80e10cde3b82039d0291e26406c3e28fc6808f012401b8119009e439c36181d90172173c8a5854c806f012401b81a904a6011a01bc047007602e402783b3007e001c07380370a42146c07c93490cfd00de0738047006e00ec05c804f076600fc02485cf07b601cc28e811b02164f8c0e5809900a2451404e86f502ea0cfc2688250813b012401b85cf07b6039c01d80b9009e0ecc039851d0236042c04e803f008e0474196867b099e4d2208ec5cf02ea18f208dc03f0092001c08d407381ce00fc024800700e6046e0e3811a80e7011c01f80e7006e01242e783db02160264028914503960bac042800701f24d2401d80b9009e0ecc29381590d3a0074340807304b20cb41af806d137e0cdc24c828301621ce439d91010eae047407082c30336230208ec8a1130a232449488d10fad039e023803b0172013c1d9803f0a4a148c28f80e72692007433c81430ed20acc19682eb01fb068409640e7807602e402783b30a3e001c07e811c808f00ec05c804f0766011c0ea80070092011c0e3803f0235011e023803b0172013c1d9803f000e173c07383db2612148c29080f902cd039e01d80b9009e0ecc01f80e70a46148428d815302cf19fc0aec2cf0daa) (q (ReplayFast.packedGroup 6 0x1f40274071817200dc2c88043007e0124251804f01860ecc28c8e470a2e144c038800703162e3c666404f8766146404b404980e2010c01b85910172013c95b838b00920ecc0aa86f48093013c0248036809f00fc03a8043071600dc8d680710b2202e404c84af08220aac1d985651c8e013c28b8b8e813301d401f80430716509401b85910b9e027203ac043006e164405c80750829025e06480c7054e391a03ac071006e14542c885c52126108401b85130a2a171405c86e3088101c601f80370b220774982837d0d8500fe02180370b22173c04c809700e2171428a9093007e01d435984210ad20272045c0f30cfd01d601b80710093144c03a403f808602642e7803700e214541ec85910b8a424c28c85170a26025c26d80b9000e190c01f8e47016e022c2fe818326e60e9c18882e1236621a40248ee51dce3b2475d8eb51dae3b3c16e93ac8117010c01f80bd006e01c404c80970b9e190c2e28513003a197a01fc0430132025c2e78643006e01c428a85910b8a424c28b803f01160aac330860301ce3474170408b8b9e190c1ec85fd030608ac0a2892b127a14f44a08689210501c602180370b2202e420a406f8b9e17f419d82ef0149013e0038337199a01bc0c54043806e010c28c811f0b2213d2023d2b7006e164408c90e70d79010e07e80370b2202e4021804706b2022c03880390a2e013c33983b322621af41c586f5260a030419b408b86b202e407a81ab0cee06a2038c0fd00a2011c079822b01fe010c1ac82b9007e0f1c03883a107460b3c131801d0d8a48e4045892b0a7a44f2045c15f0676023a038c0fd078e014402380f3045603fc0218359057200fc01b8591017201c417e9131035a06ac0ed81dd0d7a1b0c03680d702020214362808b076613f4057815f01f618444e08f7a815f03fc44b892f10e204dc24c87f3015d022e362806d078e014411580ff01ee129c07d892f152a022a07dc051045603fc026833b0c0a023a038c0fd006e1644038813c81ef08ac2e7815f1aae24bc29e922d0ea901c607e83c700a2011c079822b01fe0ae400e86790d8a1acc0388d591a9e34cc12486d881e7173c9eb93ea80e313f42e28043008e0d6415c80fd00a200fc05c8071059e023c079865d0c5e0d32079c33b0115023e69c8d611af6007c74b8c1719de068c697408b8456225c495893d0a7a0c1c045407180a208ac27e85c5075a0bd48958071112e24ac49e853d0117054c6a3407186760c02026c051024a12f419d913d0665011e02180fd006e011c17e804d0cfe0e2c2c885170275013601b8043008e05e482c859100e2159417e838b02ee0d8407e803f01721b44338804d066a06ba041c3d909e101360ac836100a204a435281a3094e1de40a8822b063a0cdc141804d097a0b0c0af833b02160b246a3404d925624a4026892c808f010c0388361006e1644003856d008e500c07d856501060e2c3618427263d020e01b859100e2001c021856d01f6159407e81dd0076432a038c04301fa014401b8591017206a43408513076619ec01c80470d7a0e2c98286f501821a8c113869e808f02e41be811b10b5010e07e8051006e1644023808300e2010c34080370172173c28983b3094e19ec01c91450cf9010e0388047010608fc03680fd00a200fc01b85910b9e07b41af86170566095c14182a10532180404585130aca19c43a88435093a0f64021863f03ba0cb40c181450a7a03ca045c5cf0c02001c07b805100920b0c44b892b127624bc4388a9505f6125c94a4071808e020c07e800700e219cc30b853901160592038c64b006e164405c85cf011e013c95b838b0cf2144c1d9849d00e2064c04ec63f2735023e01b8591017244c435e86c1260a01c41d98fdd00eb145c33c4071886e12740218a30808f011c03a80fd00a204b4038823f007e00dc2c880070b9e04ac04786730cee047430180f902ca48e2047c0370b2201c411f812b008e01d489880fd00a204b401f86bd0d820e2c982808f013a19e42538fdc813b02e428b86f5076618c40a3408f8b9e18049b1811c80eb00dc2c8808f00ea01c411f80fd00a200fc2e7812b023a00e4113860125a9023e01b85910172027400380f700e2012400e831480eb011c01b859101720e8c0ee8075053e028c25083b30a26145c33f4075808e0ea492480370b220e8c0ee800701ee01c411f80fd007e02e4095811d0a2e0ecc06086f50d7a19c4024831480e3011c01b859100e2096404783a303ba010c03a80db8a26007203ac0b91de901c603a804701fa014401f80370b2202e40038947129621cc46182e70a1e04ac0a4812d00e239a428983b3094e19d408e4071924a0ae44a585cf00e2036c4a986750c0625742f0819080e334246718d0f1a1634540388c168293230c00380f7065625146848ce31a1a343c6858c6f068a016c03882d7055e06d43cc412b806e02e4368801d0c320276289902a811f011c07e8051006e164412c809d04aa0d441cf83a70dae089c35e86c1006e023c00e85170dea3f7434f86a280eb011c07e8051025200fc01b85910d4a228c4548867111e01d444c82590c0a027445082f7068a04ac12a8351074e1b5c4528227116e0d9444b86f9075e0a4c926412b85060a8414c82a5112e1d9c63988b2813b096401b859101720d5c924825507460a640b281dd003a) (ReplayFast.packedGroup 6 0x9ac954411781de19bc7f0408984da022205ec5cf07b213c401b408b806e02e404580bd1092151405c83b3022e25ac23384f0822f02e41d985cf089a020e2528082817b00fc04588fb0072250c01d80370d4a045c2dc856f0b1a16142c7896b277225ec1bb90c112ea060c14884930dce218438e882f0c9a17641158035018e02bc2dc86d300da02d443a82a700fa08a41d080bc822f00e4045803b007e02e41d9812b095209fc4a185cf089212944b5804f07b2042c71e8e3508ae38ca085c10b049239ba085c249101a3a32045c03b007e02e413d829b011609e41c4837b00ea1b0c1d980bf1e7a028201dc037017200ec2c68cbb022e00da07ec325192d03ee6ca86691b0d00ee01d803f006e02e42e78643053603f41d9858500ea031c07c93b901f60dec19b92ff0192089403e85ca81fb173c31d8643017203f41879135224900ee01f80370172001c2c786ed0dd20ecc085829b24d609dc10f8fc500760c5c09384f8821702e401b858f0766173c085863f063212ac25781a52249042e05c80370b1e0ecc23591b4820f078c0f3889281fb11bc1b880c881f70dec89d40f9806e173c2c680c70c5602f207bc5131c9103d635a892c81db056c23e810502ae22d445482df05b60a72070c58d0b1e18ea05ec03f006e001c2c280bc818f02bc1aa8074817b286403a409d808217ea04dc09b04f5022e14d8227074209e2044c2691f01021e47b808710e502061358e6680ff027471e4075806e16149ec404d8a32049ca03404380560b6c56e403980ea01fc01c403d84da02cc499808d11e500e601f80370072171428985170a321454028803d009a022c12f809f0456160c02180e904da025a026c03f007a097c04f80370072145428c80510a2e144c2e780810c0603fc04480bd009a03a205ec26919fd022601b80390a321454028808101fe145c2e786031a8e03a401b80390a2e144c026c1ed0cf100f601b80390a2a146402885170a26171401f85cf009a00f404080890c0603fc05e8d46807b01442e7803d0c0603fc0768d46807b01442e7803c809b00dc01c85150a3201442db85c52126145c28984fd00ea01b401f85cf018e013401ec2a10456451484485fd074207b432f81e112f2181443a896912de22744b1803d07250136028823f0b9e180c07f80ed1a72358400f80e10532048413d866105660e040428605009903b62e7860301820a6433080e9867614f2063c0370072145428c80510a2e00fc040808901d202f605e80c1067618cc05080c681d300dc01c85150a32014404080ff0a2e173c30185fa81c3173c30180ff00a234e404f887512d225bc44e892719fe0a4c0158063169e4282044c0370072145428b85cf0a3201440408603007e113405080c7124e02240608046818f173c0c981070dda07b431d40c192d225dc2f08926817b24cc49386330a79020628a85170b9e08ac8a290810bfa0e9c0b04039807207b41af8081017a02e42e7863f024618f204ec26b1c5d02660358900810300dc01c81ed0102173c05c809d19760d7c04c8600813b02042ec803906be07b401f80a104f6013c04e81831c7a393472e80c10566095c1d682a105da3a4416e887913420a3449540c18da200e204ec039006e163c30b82b30de9020601c835f01020266150809c810300e406080c7013200e41af8075007e00dc00380db0092014c07080811c8a061c92240e1806e02e42c780e081b700dc05c8efe818f00e40f6803f006e02e42e780c70192064c31f863d197629648da40c9814212040bf40c78072030636882b2813300e41af81ed00ea01b44388099017b0a6404ec6d104ad026649d849b052e00fc47986a5124e021c058873710b21dbc04c86b50d6624b449c857702d2502204cd2830b56250204bce4b04d63a2201cc0b9015e0ecc25380388093028413d80b3009203c40764039817202bc1d9807500da00fc2e786a514e60acc0408097093a02840c9863f013200e437a86bd0606060c9dd80530c0205640598140813312742e7863f0ef202f415081a5045101d601f80b90b9e096430a8617015e027404c807507661274050863f020e064a04cc0750131027612c8617012e00dc04e80c10f961f9404c40c1813a096430b8097015e00dc05c80c7093a030420f86bb26d21b02063c03f014209ec12c8617012e185401b85cf0c0202f4061c03925a9025e01b8515012d02f602180532586027c02480bd124e24ec31089328183424c22140bd8676011a057c0370b0a36b204ec2590c2e10ec150840d0d7a349412a409984b2185c05c82a309520d4420683b2812f00dc05c84a51c8a36b41d9407584b2036c01b40718cde3b22027c089121a21fc043896a80930224136896a808f03c467f40438b9e180402980430676104c7d940438b9e180404f88f310e2249c29e8658807f010c02385cf006e164405c803f076612b4041403f807e00dc2898515078e011c61980b90b8a0074220403f806e145428c85170b8a011c01f804901d2010c2c885cf22b20774982864307420e8c35e80cb26e634742fe40478092270405c80370b22010c01f84a319763cec1d980490b9e152c2448f7509da37140238e9d0ad218f2024c03f008600dc2c880b9000e012425183b30a26145c28c804f01f201c406581650cfd013e05c80370b22010c01f80490946))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5a041c0250b9101f60198b4a80eb01a40b7406f80d64aea027c05f190101360158730809703447ef40498ba64202023c06323f901160699114808301ac20e403f88fe48fa01ec06b21ed00ee1f48219008a479a01cc5d507e500de1279188800f02e401b84db007616dc28985170a32145433f803d089a00fc12f80071aea05941f6815d0c6609dc18881ef27ae03a423f8e4701fe35fc6a38d57251e35a2003c03f007a00dc01d85170a2619e4362867f007216dc09585150b8a424c28c80070d4203dc023854701ce03fc02040478b9e01449b9809b0c6617f2020c2b901e6039c97e80e9011e355a01fc03d006e00ec28b85130cf21b5433f80390b6e04ac28a85c52126146427e80b9000e00fc4a18977113a25a418384410896107c0368041059e035c85d887509320a3c94a404192d2227405c831127ae391c49380c1008201ba01fc0370076145c28986790daa146433f80390b6e04ac28a85c5212602e4003803f06220b3c07380f700a201f4225403f807e00dc01d8519020e145428b84fd0b6e00e405c85cf0c06391c02484ed228e0bc4142804d02a203a4025804711e624f444b892b06e60c1c34d8105108a3be412291de808f00e401d85b7025601bc14280370a2a146428b803f0166013c020804680df0aec69c404f85e2224c07688a2809700ec01b85b7017200e409585150b8a424c025404d807600dc01c85170a2a173c30185b7017204ac2e290930cba012e2398440809300dc01d85170a2a173c30180390b6e04ac28c85c5007e001c024804b22561c841d683a305d9012e01b803b0a2e144c33f8519007e001c2e7863d0dda13dc093830905d9012601b803b0a2e14542e78603007e146408385130cf200e42db812b09fa171432e815101d201244798925125e24f444b893b06e60a14183869b092e211408191df25060cf407a4049807617142db80370a2e14542e78603007204ac32e80e90a3202e47239093028a01244a5809d1131012614380370076145c28a80e90a3216dc05c8e470b9e180c01c812b0b8a424c023806f04920faa023c0370076145c0a8803f0a32041c28986790a2a13f448489c9139622a41b9861f060e1a6c4e888450d6a477c19e89a8807b00dc01d85170a2619e436a86c50cfe00e42db812b0a2a17148498519007e02e42e783d90092011c042804b009a180c7238411009e18fc01e404f8b9e180c4a18977113a25a41628926809b012c01b803f007200ec2db812b0a2e144c33f86790d8a1b5402485150b8a173c18882a704520cdc2fe90c10dda1902025c037007600fc01c85b70256145c289867f0cf21b1436a8049008e02142e78007226a21bc0264047806e00fc01c803b0b6e04ac28b85130cfe19e436286d5009214542e785c50a32001c02385fd0c064f5c15490c1066e1bb432190870099011e15c909309b602e40238e4706224dca023c5cf07b208ac02380a704be4bf40a880e90096416c6bd8fe71f463ec2025c22b0b9e0f6402589251296029436c83ea8097173c1ec82491f3634e47bf8f950496090c1f38909137a22a43c885810d7d011e1158411008e03a474382491c71012628a85cf07b216dc2e290930a32145c050805101e608ac07f8049009e011c680824919e9012628a851701e608ac15c85b70b8a424c00392fd226a03a41678d57011e03da01dc04b01b60124042803b007e00dc05c85cf094e09f41d988490b1e02bc03a93b90ad23dec04184110112013a041d20d080a19c4301404b81b60124042804b007600e401f80370172173c35280830766163c070827b124e23ec4b58975030625ec4ac84930b562184417864d0bb2177406189768107129406d85b90179012601b80b91dfe012c01c803f006e020c04380490b0a163c03a93b90116029c1bd818c811709ec4a181831c7a09247464049809600ec01f80b90b9e0ecc25284a900a61804050804904f6249a043c0b92056020c0258039007e00dc2dc856f0b0a163c03a80c72772499432f894311f6029c4b5897b07460a0c1558377066221d40ac849503821dd438e80b100da01fa041c03f006e02e42e78083094e0ecc13e858f00ea03e4043884927720deca0c829f019209da041c0370172173c0708083076502261bd86de80ff361412382491b21011e492894b008e03c406f404b806e02e42e7825f01b6012c043902b0c7d012e06d804b007600dc05c807f076616142c780af00ea031c42493b9007e097c053803901721b4c2208089078a022c0c192130cba0e8c1d682ab0bea0cc4172867e81171fd407740898b9e0f1c33886031ef603a404b407f807e097c06d80a7009601fc01d80390b9e16e409584a7094a12a430083d900a6012449289331276091c08586210ea2364a025c25f007e00dc05c85cf0096021c1d9849d0b9e18fc257804e810f16342c78642809709b404280370172012c2c68585109204343338fe0809709a4044826d007200fc05c83b302563fb412488f7010e0234251894e807700e401f80370172173c352820f0076022c12f81170b7215bc2c685850b1e01d4053884927720c7c86081830232013c15380cb00960f6404482691fda3f647e9824908b2253a08cc0ef00fe39ec7468e4d191601ac124826704c208ec4b08795063607e208bc08b04be00ec01f80b9076609fc07781170fea) (ReplayFast.packedGroup 6 0x5640338135015e10b4023843300ae04340a28d6520820924091414580ce05140128d61038e358a0a2c067030502be09a800d015e033209bc0251f2502be0ba842d04622b1c01580e9042e02ba09ac21b00ff17540d44057846205ea023c4750b6e0fec0ff400d8352086c06685d5008e01fc043800d08e6015c09a80251efa019c12381b51ab504d6033934f0e261f1c3c1878f191a1ee46f092f719e1015e02b802516b1015e03387130f061e3c3cd80570e4a16cc6ff408796d6151409b8475028a0fbc1eb407f808e086c2ea8473019a019c03f8087002e00447be407f804a00ac03f8cfe810f1c4c3c1878f0f36021c10b8c8d0f7203a46c9408780ae03a43928e88801b007c006407f804a00ac68181e319c1015e10a8d7d044233ba023c21b08e605640238475026e2dac2a2805707660fec1eb8087028a04d2023c21b08e603340338047085606fc126807f036a4f3a126c02b011209a4902878b212e07f46ea41bf80ce17540df824b8cce3a2a0dfc42b07ea17540df8017003650346cf41bf84d200ac07487130e16083c3cd872b00a607f40548dfd048e01da023c0670436175423980cd008e02040df824b005636240f18e66849748143c78713002e32220dfcddf039e3992023c067043611cc00f8047037e092c3fa8e5c849706d412380fa8487007c03387130e2a42943c187c7057207ec03f80f18da203c2023c0670baa2c7401587130f361e3c2ea8269008e091c6ff8e0124de374a023c047046e0c948104043864a010a11ed009049208a211dc6691bdd08a65cf8e52844f19bc6e64221848e3ac210fc2690119087602d80611b15086e9d780cc83f319bc8038e53037f085c0df41e99ca635440308020819b06a406681de839f005c9e541bf805603a2096c01f1ff1047e3348dfa81f3405c6e880891cad03362ea85d703f203e406641099bf2022474140f98772007c00b801b002237746ce8ced24060fd475781a507ae118421040cd84362ff49a2821702b21cbc5848475026e2dac2a2811f025a2dac2a2847502b22ea407c8425023a0334276810907ad047e5b58545026e11d40ac805707660fec1eb84ed0cd207a202bc47507ee12a41eb8ca30f6a028c08f81cf037e015a096c42307de04b406642199b1e0864740421ba02e406c6e8805b03c5086600b824f136507e62eb85d5085a07e42198ba917fa085c07cc067064a19a407c907c83ff4afc3f541f98866405c80d8ff92032085c00f819083df01840bc41ed842e03a20d3c0610056487a0abd34308420ee42e9815702ca112c36086bb0b6a0dfc0d341e9a12a3cca0a0c1412731008610a80211909079e16e9078830b005c123818503fd0796015808c83c7091c0da41e184922e7a0efc50b20ad022600b824701110776848815483b746ec6164177803e06ea094c1290d221a3c0bb41d9848e22420ebc22d07be337a0eac08b0da20cc49dd834f0c3203c433d86450f861a542f141d3878e132c11741d1849e048a0e5c06b038f09240da41b780d606da0e1c025148d07061238122837b007c85441bba69a33720dbc7110f7106d610b826b219e1e5c3ca87890ef612349024007800e44220d7c0071d6d06b600386648357001c50a41a9800e4f220d3c00726ad069600390cc8343001c923419b800e45720cbc00723050656003910c8017001c005418d84d6115c0c64193842e03d20c8c647101103d638990a50f1e03d20c6c8210e8d0626003916e830b435486741838e221c920c0d3b7131d05fe10a92a482fb001c1da90cc8047138c171802321f2429a0bdc007221d04ce0038c76804f0f9c8eb400f801e04cc013417980564d920bbd08f08ae189a0bac00726d505be134845e82d7001c2e8416780ba091c00b90d682cb4d0c91341638a3e146c0284161806643948684007800e121a0afd0a319190576126806b239e005c3c187990e5a1f7c03c81630835056e08b8c9682af4ee42c992e282ab01ac11e40df88d2037a0a9c61b04d627820a8c56b10b5052e0d88682829305246fb82471f5105261268320828f092438c414588462dac23a86e1010e16142a5842d025a480c0664141a1221c9209ec79b0e5a4272066c7b5019a49541d192428277001c9e641398852409a09bc55f16d504b623a84ef08460f5c27683b282571f843e3841b096a0f0a094c02b00ca4a72092c4e12165048e00888f4821b04e4689810d043a3f2a090d2792031047621784250765046e3338e8e82330b8c3a6400d8232005c0068d34823336e40088cea822f018c0338e26821b0854689410b9ca209a47de4107817204163378ba882070afc66040ff82d640ea07cc24921b503de16e8325143d03d6158820a81e709c48b38029a20e00a2078c68109764752077d1f5089a49ea076c2db010903a603182690c11039e5928bae81bf11dc1d9402980c200a494540db8036031a065c2170036428c61740c7805e47ea061c247219103063349034817b03447b140b9966e3fe2059c2491ff9025e01282dd012d02c61be809e815f19bc7fd40a58cd23fea040c0a50102390a052c26904da3f3204ec4bb0039026e0038a14812f004410a8eac811f363c1238e36811b01742d6408b8aba0072018c0311869016626793ee807700ac02c4027804e00ea009c01317ed022601588fc810f11d4655408580c6)) (q (ReplayFast.packedGroup 6 0x46ea029c66f00a6039c215811d028330cc23883ef093a13441e3411d9b9a2e1c00b822881cf039c08e847300863bac6d780171c4a31c43c793811eb904760218f5681cf014c021932f08e604740738d831c56017412381b5007238a208ec10100362e0c0bd40538cde014c08e81411ca23fd46e58f0700c611cc00b8247159e3ffa0a0cc33089a152c00f823102de11cc619854b089a05046d28d871bae018c0bc82e31bb1050602e8247028238645678e5c82df394c6e6824702830174638826902321e6c0d893c5046d047602980431eaa010c7ab84731b5e007c02e8247023a38ac5678e12823b007c9e540538cde014a08cc063005609a4399405380a6007c00b8dca822f1e6c75840a18baa05aa029c0430772069405082310cce045c2a58eb303920ee40d28053023a059411e86bb08e61bfa029c053097e47543e381151cbd045e71280e7a79636ba050ce511b96042c0f240539d8238246cd87b701123b1a021c66f01ce003608b8053008603ac050800d0232007c00881ff00a6010c1dc800d014203ac08b811902b2007c00d8205034a16dc005842d0fd63d6c23c9095207504660d781c702de06bc01981410232063a0a0c3b9034a16dc019815902821fac1ef844d00ce49720b7c1af006610b40df821b0232019c0b7421b8772056400580d5257e0f7c57b41af835e10b45d441af835e053410d41af877205640d7821b82324dea0d7c00b26fe035208bc0530086028400681af022d07fe2168d5e83d709ac0cc41af885a04b208bc117035e071e21681bf806640dc03382170e261e0c0fd8249086640e20d7c117006606ba0c7c18f1ae506be80b818fa69e07aa08bc117030710b47fc4117822e04640758d55029b10240a0c14d2569045e08b811980ce004a08bc1170772068401980eb023205046bb806704d61c4c3c792071af10506075803302b22b94204844d278e10cc107814720fa050483f414785c613940b0411982b2349c0338ae508121c4c23c93c70f1e3cc41078724822f03ac019937f1aaa0f9c7628083151903ae07584210a8a1d42075c4770ea1010e0068053014203ac0e381bf0086007c1928117085a398a08bca1f05b606bc0c7842b042e051c08c4043837e045c0198043032639fa021c117269a06fc0e3818303d6010c0c741bf838e10b40df801f1cc6010c0d741c7838e07fc00f801b040b10b476641ff8066045c0f187130f3607fc0749155042e41d4215903683ff4d340f58bfc83c7383c0658e7e838f10b40df801f18d506fe01983b9022e1c4c3cd866922fe03320d7c1af1e31063e0d78f2c830700cc08b87130f1e09a4902842d206d045e0ac811682df35cc6888a8103d503ae0508053085a3fe407580d70142003400f817519a6395c086901c823306bc79740fb816a13a43fc873a81d7014c21680a1001a03ec63580ea81f7007c075ce57172a09a43cd81fd0866406206dc2151e824622050c66f00a610b40d48b3680b7007c59b405789c2006c01991c915b2036a029c053023e04d4029c16f001a00cc050805300b6005c21587130f061e6c646901722aa41d2029c00d00ae05bc05080330856091c02d80170e261c2c3c1879b0e56014c08c866922aa41f206fc0331dc20296135808c814305bc00680a10066005c02d87130f06323464140a18066005c02d87130f36091c75886670e161cac1dc80a1213a03ea050c01700b600cc38987830cde0292029d20d080a05d421480770152014c0b18051044a037c07580a082df05bc0c1811f823e37420c1c13502df00340c1805b0066005c389879b0f06091c6468eb11702405c1dc816e83070034019801700b6199c38987830352063c019801700b6199c389879b0772060a0d4c3b90462002a0d3c1a12075063e646903e8307091c75881a1208505be0d0901a8233406401b8d5481f7068477340a58856409401b8ca71ab9015e0068033014a015c07d8067002e1c4c3c18c8d1639015e052800d0066015c13481cf1bea48143c5909701f20c948784057814a015c0068183023205ba0c1c067191209a400b8089048e31c47fd879b18f505be1348033040a48143c590970cce07f42158e048243085c99a40a5824203ec0908b13001a00cc02b8121002e2b1c03381ad0149051667c80371cb5048600680330242087c6fd80f71ba1048609081358cde04be3338dd88243003408cc26900660232086c4e5023101fe03f90a0819b068483f40af834240a2040c033269a1c2440b827280af015c5898057001a00cc1348067003e1c4c3cd81fd0102048202bc00d0066015c057824b042e090a057c057001a019c00f80330e261e6c3c7889b04d2085c33390231c020c94123823680af00341dc805702d6019c00f80330ba60296389879b0cce027672f917f1d21015e1dc816b001a019c00f80330e261e6c11885d30102199c019870921c24d343e88057186e11740f7827107a20b4404a84db036204bc9cc8f368103007c00e84bb034d01fe15c818e80af381c0b79084808f027490f400d843603340068f6500ae000400f801100fe011c0408473085a3592040c0cd043600347b28057003e0044000807f008e10b408681410866358a023c47302b2011c2168081014a399c82180f71ffd029605292050f16425c8bf8b36814b029481f4057843600347b28473019a) (ReplayFast.packedGroup 6 0x3fa046c0c11fed00560bd801480ff01fc00240878cd239f203dd00f02063b6a00cc66f1ca9005600a801900563dda00cc00d005a1c543f0801900f6379c9f6904480f700b438a87e100f61ef46f2407b805a1c543f093ed245d0066006802d0e2a1f8406b80191bce39b482285330a5a487c90a85071986331426287ef08a2106200cc537245d0056006802d002a00ac7358e6d261a382a00ac00d005a00143948743003201ec00a8de7208a427c0239052802b14dc25f8de5002a0afc801407b9da614dc76a4019805a1c543f080050e86006403d82bf214208ec00a824f097612fc03ec01d20a501ee76987bd1da900b603480611b19006610e8019005639ac7368e0b097e42b200cd0031b9a401476084bf19ad003600c800d175a003400c8f88801b00641dc800d005a01ec0438c33018a113423a808d085a10cc0cd807d011e40ec8169039206e09ac0198198811f007c047803315de41dc7969075001609ac16d8eed211643bc58c408fa0a241548298217032101f61dc819b086610b46198475089a023c03e902d20723c646af803304920b6c10a8011165901f698c807d26f5023e2a580eb018a30cc05b840900a24f1c0a78223199a1b0c37f926b013d02360438c33005a11d422680c50032023404a808f0066029421580ab1bf237d40f58df6815700640438c33012a00b4062808d08ea023c052807b015603440ca40a59bba40ec06e9036812b02340438c33005a11d42348477018a01ec00c8095014a0e5409c40ab8066040c06f40a580663774052903a812b0ee46f39055002e0174135819b23a219a4799408d810e30cc0168475089a031403d800d00320ee4046808f00662bbc6fa800b02063bb2047cde720a24154123805d036902361dd80870a96055a043c07b001a006460c407b805a006408a8c33018a11d480d9005006609ac0438ff9085a01ea043cc3308ea401401980c5203611341dc807d15de355480b808701d6066c2048f0d278e083c0a3901c810f09ac03dc08d1ba100b603d8019011e2c2400c800d00f6023c01580ab186610cc2a5844d085a00b481c824904d2018c11c87970f2a43843bd8095163206c476680bd27b500b600c800d00f602ac619844d0866023c036801f010e042407c801f00c609a48e8802b01d20464389870b005a4724108878f220a0f8c1f0857d24b603ec94f4087803e4234619844d0a96018c043410983c2414a07cc01f07ce08541df878f113502ae60c808f9cae060c00f84330113078480c407b80320ee404480f90156023c6c7801700ba01ec73680330336387c5148cbf198101ee04480ab003201ec0a08e628157006403d808901f209a40e78ddd085637dc0fe87970f12496c6fd4037849e02ac01b40f98772395c6e88247203a28dc0cd82e305d1022600c800d1b62073c713407b80320eec00f807b023a30cc2a5844d011203e401992710212055c73f410984d2018c8e893cb1b5103e600c807b023a022400f80f91cda023c6c78e1f08e601745678e8281f330cc2a5844d003e018c9e58de7211a021a044c3bb0a96022203dc01f00320ee403d8033023a30cc2a5844d24e203e40848df50206069476f41098a960eec0ab40f9877602260ab80f880f7007c1dd800d00321a9408e8c330a96034c226849d024e02240a4825902ca112c2b5818b030e0c7c0d881091cda363c740847300ba2f2c741827b057e054c5f9807b15e90426015826900c6483c11b40898032047461980891cda023c6c784731f82017474187b7036a39fa044c019023a30cc00f8063011211cc7e087b7026a4a340844135803e4f2c6fa4089803204742a583bb1bce02240ab9050824f0ee407c813b2009047600680191c4e007c9e58db0822b00347ac8019803210b40d48b3c81cf08d41d84053973e1174124804384d600ac0318b9f023204540748709251a05e4122836f104e084c870935b0d5e4a7a00cc3b900a604740738043186603142268019085619bc6db8f8f04d6049a00cc053023a00cc021854b186611343378db71f0a006493881571f15039e02991a300a62bf40738043085630cc226811d00a60ee4134866f024f3e3422f819b0f2e2e14779411d823a014c0218c3308ea2b3208ec0e70086014c33781411f0d039e02991a300a6010c619854b0cde01742268e311f0a0064118808784d200ac64b93c10231010e02980431e89014e1dc805301ce30cc0628087033604d4019844d002e091c02e91c90e26137c270879b1d623ce2043c11d00a6021c9d7411d8772039c0cb811c808b03440a18045024e136c1688160823b014c073816b18661134062816f02ea034c0c78de11b96369c135811c831f005c019824700ba1c4c8e4879b09c23ac478d416f82d600cc0738c33089a152c02980c5003e08c49388eb3038a05bc0ab819e82df007c123805d0066487c38991c9097e1e6c2708eb11d4105ae0738053186611d411380e702d603440ba416b802e014c0738c3308ea152c062816b205e091c02e8acf1e2e034c0e28eb282d7005c0738053186611d42a580c504623acc0e2824700ba055c0b7802f02d505be79081b51e4505ae02e921f0e1612fc84b8eb11dad055e1dc815702d5014e0298134823b0b6c27091c480a719bc00b805300660ee40738c33089a01748e484df09c2066c78a40e78086))) (q (q (ReplayFast.packedGroup 6 0x1d40d9803d201a021e0d5902880eb48dc0d58b68806300b40068007006a008400c8667006100b601680ac80c346fc72b4037842e14dc03487130e16429487b87830f1e20543af866703f648141058075068609bc132862105ee17942f386fb0a1a4dc2016d2ef000e00d4006802d004100c601a80310356417a018c035210500b6016802b03da401c0559020805b01a401587150fc22d8c9469016804300dc010801b005a39d43538e771caa383410b80cf1c3a0b6c270809c805b006c060802d20ce3b6c0678f2720d60b6c018402d803619bc0604021806e0084043803300c2032c067802c806f00dc00d80cd003e006c008866f01cb3b6c8229033281a35b2066ce55018340448079119042e06cc80a803d9716429a01bc021010e00ac03087130f1e00f401b80c10157175c99d4037805600da01ec02b00c21c4c3c780aa8043008472a4035800e003401a803d015b2c14589404d88ae42da01ec009007a006c0268459015a03749d280df00e6033206ec0ad08b2006c66981b301ba4072056c01b0a6e0494985404d807a004400d801f26fa3b6c8198ca71ad900f60268b89007901369be9374806b001c01a80f71eee00e45634035800e03dc02680350072041a01ac035264600240d080e4809b001c00680f301ee023c07c801b01f602b4337804d1acd03ee6a88ff5194e3b0207cc02b00d21c543f080f9007204146a78ff904b6113485b40f980564c8c3ae900481ef08c400480a103bd03ce079808d00721fea079c0090462028482240eb842a009407a40e9a1be2be2072c1e92015037e22d80f28197018401587090f12032c0868b8d20dd032e7948f2b05ba2dc2016c7090f1200b410b8eb901963b72060d04d0182411a052c4590149037627282e30be503161ef8a3c816b3c3c9d990228043018401587090f120082052c02b00c209a408c8c9702d243da04ac45b0085001e0038095162502763f3919c812b001c58240738366319a026cf03080a01ca003c04d000e004404a809d01ee35e204ec095009a001c00d801f001a027405280b508b209a419290f2816b0034003801b009a025400f809d014a000413480f7064a05543cb8789240a415c7819078814b3b6c1928a1f05b605f4793409d81ee40f204cc17b20090256003804d032a04b2026c007009a024c29b804188b209a40204031971a43e401840938cde01de00692008083026402081f50fb61e2444d404d809a001c9d785d7031201da047c3b702750136003801f009a00640ca80fe809b007c006819500990066337801880ef007c59e404d9fee03dc81a40198a6e004400b800300022d8c138845b009a1f6c0d981b921c21e244108093250e0394312849b0426084405a866726ee1cda003c0191626001c006801926ea00f6019845902b209a401e811902d2056a01dc20f0301006600c8b04806f07b48364021a466404200cc00d000e2e249be40078032001c5894019801a001c8b48019005609a407e81ed202d00660999169005609a407e9004800f00340108007006e0064591811b0cce06ac74581cb1d2100de010800d00322c8c01b8ac5076e06842ea91530cce1c5c04e4037814a1d72003c007004200dc21e8ac50a6e01ac00e84bb215900de06e8021801a00540fc809500c200ac389879b0f1e0082016c66920dd00860158269240a40448bf809b20d9005609993ae800f00340168015000e00ec0108e6d1cea3a046c7803719fa0fd47818e7f042e086499a8e830f0648fc3ef844d083100de0e88d8e804300ec0038015001a00b401580c50042023c01b8dd1032637d201bc02b006e01dc6b981931aa901de1278713000a1e0c394933500ee083c953408fa0ea1cbc047907a80430ed478193cb19da00840d08df8818b00ac6f39053018a41440c99004818b00dc6b3824f0056101480290a1057e01ce1168ed48077001c00a800d007601cc9e880c5001a00b406e811b049e1ef43ec87290ef601dc0fd80a9041e462c53040dd801a0062062c00d1e0604dc01687130f3603146c391551b21031638987831e0619bc0a240a59e0604da039c02d1cd6362c737824f0eba048c01787bd19f6386c3ec87290ef6427c03b93351c1602a410791e08077001c00a800d005a00ac38987150f1e1f8401d803900e602945b1808f1bfe064c6eb40a58156023c6f9407380561c4c3c7878300e60256015875c80e702ac039808f8bae0622039d071024241b2038c66f1aa500ee0158007002a0034016803b00e237340c98de880e300ac38987830eba41240909046807700ac1da81a100e200b401587150fc200ea038c75d209500ee5b181ef209a0b748014007800e2c4c0038015001a00b4038811f001a00b41da809b02764d44946803b03ce405a038c02b1bce40140028743003a12ec26b8a7d1da9001e00a800d005a01c49e883b500561c543f08227234e2d8c003807280e32c1400a800d005a00ac38787150ec21f84047809516c614dc0ac801d0116026c26b831f21a601c204acc710f1e029404a40c1842e3ae204ac09b012a02ae946901124de41ba052c3b502750256809866920e5023e016802b0e1e1d843fd853702b2007404584d7063e434c76c4015802a0034016808f205a398c01583b7027640dc0c98ff8811f00545628015001a00b401587150fc22b7c0468b630136) (ReplayFast.packedGroup 6 0x19a407a820f1bf61b349e34053808e0104024c17b2631011e3378041802a001c0168021001605ec0239005008237440d1814d016e00c48c8823f00e604fc78684f300924072020c007005a05ec802800b001a01b40ec8445203640740208f0d09ee012617884e505c62672020d35d02f6071402090e8808f00540358047269a04aa01dc0330e261e3c0e2803b24623ee2023c17b23550106024865101c213c200ac00d002a0232018c549039a061a00ac031000e00b4010800d25ba005201dc1c523e20314874401582f6403c01d8dcf016e464411f8073027e3c2c2708014807701740198040806305ec00687fa804300845d58b3d004300b403d8021003a001c0158031006b01ac019934d0e2619a407a87c70f06083c77182bf163200d49db93c6806b00cc6fb8177011100c6015800b0b9a3b146588cb500d600cc352934d0e121f443f087c7103e063480d80310582407426e80472032475493d82490c1e130422a844f252100c6850803b18d100ae035866f0066199c0de8eca803b00cc015801d0062040c766403182b2010a00ec06d001a076480d85d3088a194400e80310bfa1a742b184d8805719bc59b805f00664d3490f87e1096a4fb2010c07b005a001c01a8053004205ec8164021800e018c04c82bf005a01840bd80b700f200bc78f81c526fe027c12f80210056414a03cc2bf00d64d0485084bb049201f2030c1331bcd014e036805f00c2014c8168ecd26da0afc0c2903a80a7017c123808f057e040c86e816700a61e0c18f87e10e5a4fb49258078811f091c02f8ed50baa4db492781171dc10186802936d04b61134030403580f6001c047866f006a02560bd8ff4806b001c04a802d097e4e8c017812f02f602dc78491dd089a00d204ac17b1d81023e59e824700be19bc04784bf243e475402987c6811f091c02f8ec10baa4db492781171d9101ee0069375001a42f4006802d000e023c03d8033231e025415f9200812b19bc25f8dcf016e02541ef8ac923b23c2c22691dc812b4ad49e38131041e038c3a28a7e80f700cc03d8033231e199c0819014811f023c0bd9044812305ec801408f82f648ba044c03b1bf1018e0bd8ed4805b018c0168195003e2eaa027c069048e04f40274063832a018a042c03308ae03a4392407f87ce05fa037c3e7042a00cc7d1820905720f043c74065842a091c2d980db0efa097c84c91f5089a2be2031c063005a00340ed806500d201bc03a8ff880df00340ed802d00c601bc0324073816e2c8495a406f80d200cc352806f00ea01cc80c407580661c4c3d1879b01fa03d45c0820103e60ada039c0690e2a1f84389881d0f36455412481f124f6485485f8cb51962183c1a38455089e0f8c296929080df00cc034804680cb00cc8198067201e1c4c3cd9155008e41a201dc7150f8e00ec8524063826600b40ef4061a03637441358247199d014e3c287170405014600692d8805b19bc0ca805b001a076c016802924010106123807e805b023c8d5402b803a10fc26c40159e160bc480a84f705c626740054007800e2c4c5828007800e076c00a80d10056006c91d801b271500ae016802b000e076c00a80d30082018c13487130f1e481479680ed202d0106016800703b60054337802b01a6018c13487130f1e481405a402d801a001c0ed801501a200b400d923b0036007c06880d30cde3afc7618e99007201848c6402d801a00540168053201e01d480d85d3267500b6006800703b60054337802d00ca4802016c2310056034c38a87130fa21e3c3cd8b99005a00e4900807500824ecc806820d226501069c88b7500a231f2016cf072766400200ac01500de00b40ca801f163d00b60ca806f0036007c006800703b601cc01680851d9a01048194085802e007c6ee402d80de007c00a8669005901d601580630e261e6c5cc8094808700cc081806b0cde4d3438980050fc21f1c3c18729008501be00a806f161201ce337801480df0054029c26900c600ac64b82b50109010e12393ed21ba01e48ea92a10aa20af40ce85070eda131200ac00d000e076c00a819500a501060d18269000211640208529008644da030c4e10b8d014e00d8017003e00047288ff71b963afc0d1817b1fea116408580410a52062c021c187063e052a016c17b20610056030802b03da005480b8b7f002b0054030808903c22dca00ac019001a00b400a80431cae014622c86510ba609a456587db24f5010e582865108b242bc11f825c802b005401ec133200900d6855927a80631c1400e402d80c200b4018901b203a09c401581288063014c9c3402d8c0a04cc98180432015008686c806e80330034900900e800f00d4003800d0042006401692e10062004400d802d006601a422c866f007a4e9416d81b3171a01cc3c787cf0e6a1d3c47c8091268e0f7c054813100a235e201ec4591e2201cc83c4031805a00cc034803103262c6a018d2ef005b00b406e8060805b029472b802980661d7200cc00d000e00d40108069005a000400f8011003200a47368e5703c6398ca068cfc80532c1400cc02d0022006c00f800d000e00d40108159003219bc9d2810101be035498c80ab1aee503481d4019805a006c0068007006a008400c901719a6085c014901b03564012014c45b04e200a49434019805a006c0068007006a008400c8031042e)) (q (ReplayFast.packedGroup 6 0x405c8078f0d042e00946e881951ff20f94011802100823554762940b010611343c3879f238d008e004800f202e001c0128dd1032a3fe41f2800d042e0f24011822b081e24c40054023a02e085c0ca8ff907ca4a9480c80b700450096007800d201e01ac0049017042e00cc0038017191a091c3be93b5190e1e6484c82d104be0c7c64f808b03b6057480c4013801e00240038013002a401400c80ab20350066669801b01ae32f40348159202e186c0db81cb036a009480c823f048e35546e880b714f20ea436b92de802b003c04c4013801e0034807400f8cde00ac00a809300260024003802716fe199c2709389001e006c0178d5d00d6006402b8dd8804f005401580930026002400386672046009c00d8028804f199c017823120021d7400b8011004e08b41ef8e58804f14dc0808d171b46074c1ef8aa90f9a1f7485f4015802a46ac3338086802b004c049802b002a001c0139389003600bc0db4027820205648f58667004e021c8d54027805e04041188667006e005c0089001005a009ca068d5c804f345c0138da2805b00dc00b81cb005900ae337809300260024003802b16fe203c019806b0a6e4eac00d80308057024c0098009000e00345bf802b0cce4e3c806880f003601ac29b8031004a357400d83f5007e40a413581cb009e409421e8dd88063085c389870f21ee1e0c3c78761089a07ec902825f046643ac053402d9b9a10f4804402b96fe01ac11891131fea431406b81590cce02ac7ff81b5039608fc1238ffd01161b440a892df2432378a014c4e10066085c0338709018e432465290a50e92097c119844d014e06c40b680d90225009e1fa9261045d008e0ea808b06f602c2009c66f032a016c01180150cce4004009802f00d61c4c3c7928905aa085c85282b92192031c1198267048a09043849099003a06dc0038e79004e076c01491c30056068c01e929b0062133c539402b858e324464791228053373404d8dd6804f1c3c3b0853702e605c408784b9097e169c1634023802600240068ff72022007c04884e11fc9007602e80c280270654009401980ba057a009cb37002a00640098033000e00740ed806b0cce503c84c8789079e2dc426d82d1239a3c5200ec01f0051006600983c90012001c0068f0b20223fdc10b801f07ca00646e7801d004208ac20789310335008605b91dd089a502a00ec00d0012404410b81db00ce020480a40199fee091c8b1401580122dfa009c17b275d002600a8013000e006400b801b00220024013801d03b6034c068802c803b004400d81590cd200749c98101035a03546538d76803b42549c940098032006c00f80150026009c00480bd1d99002600f801b1eb6002484a81a68033008c01980150032004c0048007001a0074013802b03b6034c03580210cd24dec90684050ac622542268f3323a217e412f820f2186028c0538055017e07347b483b2803b008c00a80190026002400380270056076c06980d1003a01ac0108039266e4dec01a81a6807342c401a8d26805701a403a40278cde0052011c013002a19bc8469318802b009c0098019004600ac00481a10072005480d8c9300d6115c00d91cb2039005600481a1005e040403481592036005406a40398026008c096800903420064013901b00d606ea016cd9d1a2202dc906840502c608ba013c023004e004a015ccd3003601ac00481a1004e4d343f092532035009e00480a12009008e00c80130cce008c019802b09c201ac016801b004e0024057402d803201ac0198013001206846528457205100ae035802b00364e3a015c033271a1c543f08009034201348144027a16a14dc9c540238cce008c009866704624002011c0392019006600c809300a1008600882150bf200cc4fe87130e12097c135878f213243441688c9f03423cc200ac45703ad004e0ca80150026007c5d4866f002b004c00f80b88027001c016800d002a0084013802b004a0854009866f206601ac0bd902d0bf23c6402080231bb9004e10a8025001a00ec337817b208a01bc0098235265900ae337937a804f0054013800d1a9e3fdc04a806b024600ac0594041838a4f0c020831f04be0774104402b80d64d344fe87e104be09ac0778ffe804f008400a802d000e003401380991aaa403c015807f203100ae10a8085203601946e8901d264201bc786825f0081009e7ce802500ee00ac03583e7000a450425987c1004d01060d18031038a471c04f8187089a02ec2a18045076500ae035802b024600f6124817b201100ae03580250386001415c87c101e1008e02e81c080430054010802b004500ee03580f480574dec006802b00d603aa015cedb057e025c8354023804200547fc800d007a00cc6aa83e7201e3b140358c1a804319bc00a8021005600b4003803b0066353c10a8ebf00d646f44fe87130fa2097c3c790d105a2400464f80231e0d00ee0158d4f004a08547fa806b076e1c4c3c7872503423ffa015c00d2179008600a8021005619bc00680331d8612fc01d821507ce020c8b0878701ce001201dc00d00e1008600a80930cde04cc0358ec1097e3544012921e802b01040108ba90029008633780158082001c01680211ff200540bd8ff5006601ac9a6803b0e261c243e88f070f1e1d24568844d19524002020c015000e00b4020804700a60564021803300d6) (q (ReplayFast.packedGroup 4 0x2c16d8b8d0f1e1e1c3a787df0ef6008c0ca8ddd016e4644929823f2076476c15c804b2536016409884d5019206c40884023832a357a010c159042e328406980d11a223b346ce81d307be0fd476a92ad1dc500760ed8015003e0014007801d0cd2065481e401d803619a49c982db171a1e2c3c690970f422e040fb82b6802b0054004c005001e00245fe4015801e003400a92d90009005600e8033002a00140078048803b001410b803a802b0054002800f274a0074002800f00a100760028217185e1e043d0877f212e1e0c15f801500d61c4c56d8325040e0ada00ac005005e0b6c7f982b9276a08fc64a82170bf204040078007001a007403580670492076c76d8df120d2464402586d1016e2d5c33d4005802a00140078009000e0034010801700360044096900f202e37446aa80232036072c21e90188047324c0ac8ec5042e04049df901d200a1f9c9564021801e002480b8005001e003410b802f201e01ac389878f214e407200ac00f002a06547fc4015801e00140049017042e00541f292ad203900660ca8ecc80270654819400b80160ed48164005801e0024003800d002600cc010900f202e085c669801b197a01a4002877b03f608fc00c80310492406c294901926764ee485786ed0dd62ef2010c0130066003c0048007001a) (ReplayFast.packedGroup 2 0x121c91180030cde000c0008bac8007000c0008b2480073e24000c009002a004400d801f001e003400082171db640cc00980e51d4a08b41ef92ad20d5000600a80110036005c00f8003000200140078007003a085c010801902f6002c01181951e3201046ee402382f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34233 : (runProg 6 (evenMask 217) (s34233,get4 s34233 0) p34233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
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
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h69 h82 h83 h85 h89 h102 h105 h114 h117 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u38 := (R u102 Z1924 102)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s34233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R (R Z7695 u89 89) u123 123),(R u1 Z3 1)⟩,⟨Z941,Z4702,Z941,Z941⟩,⟨Z1858,Z5544,Z1858,Z1858⟩,⟨(R Z2677 u114 114),(R Z7025 u123 123),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u102 Z293 102),Z4026,(R (R Z7832 u105 105) u123 123),(R u102 Z293 102)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4924,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2023,(R Z6113 u82 82),Z2023,Z2023⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7153 u105 105),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨(R u32 Z1426 32),Z5108,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z6743,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7325 u83 83) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z660,Z4430,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5260,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R Z6879 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3493,(R (R Z7497 u82 82) u83 83),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R Z7719 u89 89),(R u1 Z89 1)⟩,⟨Z1015,Z4745,Z1015,Z1015⟩,⟨(R (R Z1923 u69 69) u117 117),Z5686,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2797,Z7064,Z2797,Z2797⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4070,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z4992,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R Z6342 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z3094 122),Z7184,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z548,Z4248,Z548,Z548⟩,⟨(R u21 Z1477 21),Z5145,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2285 112),(R Z6768 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,Z7364,Z3339,Z3339⟩⟩,⟨⟨Z697,Z4498,Z697,Z697⟩,⟨(R u96 Z1644 96),Z5294,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),Z6912,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3559,(R (R Z7537 u82 82) u123 123),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z161,Z3862,Z7759,Z161⟩,⟨(R u21 Z1096 21),Z4777,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u102 Z1971 102),Z5768,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2837 u117 117),(R (R Z7096 u83 83) u89 89),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z389,Z4126,Z389,Z389⟩,⟨Z1324,Z5043,Z1324,Z1324⟩,⟨Z2154,Z6566,Z2154,Z2154⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7239 u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z594,Z4310,Z594,Z594⟩,⟨(R u32 Z1523 32),Z5177,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,(R (R Z6807 u83 83) u89 89),Z2319,Z2319⟩,⟨Z3399,(R (R Z7404 u82 82) u105 105),Z3399,Z3399⟩⟩,⟨⟨Z748,Z4564,Z748,Z748⟩,⟨(R (R Z1736 u33 33) u50 50),Z5356,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6955 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3632,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3884,(R Z7789 u123 123),(R u1 Z205 1)⟩,⟨(R u21 Z1149 21),Z4863,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1999,Z5858,Z1999,Z1999⟩,⟨Z2891,Z7129,Z2891,Z2891⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨Z1377,Z5072,Z1377,Z1377⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨Z3228,(R Z7274 u105 105),Z3228,Z3228⟩⟩,⟨⟨Z627,Z4366,Z627,Z627⟩,⟨(R u96 Z1561 96),Z5202,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z6842,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,(R Z7443 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z777,Z4646,Z777,Z777⟩,⟨Z1819,Z5399,Z1819,Z1819⟩,⟨Z2648,Z6997,Z2648,Z2648⟩,⟨Z3670,(R (R Z7614 u83 83) u105 105),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7700 u89 89),(R u65 Z32 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4716,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1864,Z5565,Z1864,Z1864⟩,⟨(R (R (R Z2755 u38 38) u50 50) u53 53),(R Z7042 u89 89),(R (R (R Z2755 u38 38) u50 50) u53 53),(R (R (R Z2755 u38 38) u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4042,Z309,Z309⟩,⟨(R u32 Z1209 32),Z4930,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z6146,Z2027,Z2027⟩,⟨Z3006,Z7159,Z3006,Z3006⟩⟩,⟨⟨Z522,Z4214,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5122,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6749,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3319,(R Z7344 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z668 u69 69),Z4450,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),Z5265,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6891,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R (R Z7728 u89 89) u123 123),(R u1 Z99 1)⟩,⟨(R (R Z1037 u82 82) u83 83),Z4757,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u102 Z1955 102),Z5703,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2818,Z7076,Z2818,Z2818⟩⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,⟨(R u96 Z1245 96),Z5007,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z6381 u82 82),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3108,(R (R Z7202 u82 82) u83 83),Z3108,Z3108⟩⟩,⟨⟨(R Z560 u67 67),Z4262,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u21 Z1486 21),Z5150,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2295,Z6773,Z2295,Z2295⟩,⟨Z3372,Z7371,Z3372,Z3372⟩⟩,⟨⟨Z719,Z4514,Z719,Z719⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R Z6925 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3572,(R (R Z7547 u82 82) u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z185,Z3868,Z7771,Z185⟩,⟨(R u21 Z1102 21),Z4789,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u102 Z1975 102),Z5777,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2862,(R (R Z7100 u83 83) u105 105),Z2862,Z2862⟩⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,⟨(R Z1333 u58 58),Z5059,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2162 u58 58),(R Z6593 u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3180 u58 58),(R Z7244 u89 89),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z601,Z4326,Z601,Z601⟩,⟨(R u32 Z1533 32),Z5183,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R Z6814 u83 83),Z2337,Z2337⟩,⟨Z3424,(R (R Z7412 u83 83) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z763,Z4574,Z763,Z763⟩,⟨Z1765,Z5362,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R (R Z6969 u83 83) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3642,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3976,(R Z7798 u105 105),(R u1 Z212 1)⟩,⟨(R u21 Z1160 21),Z4885,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2007,Z5887,Z2007,Z2007⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7135 u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z488,Z4176,Z488,Z488⟩,⟨Z1385,Z5080,Z1385,Z1385⟩,⟨Z2212,(R Z6720 u89 89),Z2212,Z2212⟩,⟨Z3236,(R Z7294 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z634,Z4382,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5211,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6850,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3455,(R Z7459 u123 123),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4658,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z5406,Z1828,Z1828⟩,⟨(R (R Z2652 u50 50) u51 51),Z7003,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3688,(R Z7619 u83 83),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3793,(R Z7706 u89 89),(R u1 Z38 1)⟩,⟨Z990,Z4733,Z990,Z990⟩,⟨Z1868,Z5575,Z1868,Z1868⟩,⟨(R u102 Z2774 102),Z7049,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z322,Z4052,Z322,Z322⟩,⟨(R u32 Z1216 32),Z4936,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R Z6191 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3015 57),(R Z7168 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z533 u9 9),Z4228,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1450 96),Z5132,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6757 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,(R Z7348 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z676,Z4466,Z676,Z676⟩,⟨(R u32 Z1632 32),Z5270,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),Z6896,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3506,(R (R (R Z7520 u82 82) u89 89) u123 123),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z7739 u123 123),(R u1 Z103 1)⟩,⟨(R Z1041 u82 82),Z4763,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u102 Z1959 102),Z5733,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2822,(R (R Z7084 u82 82) u89 89),Z2822,Z2822⟩⟩,⟨⟨Z377,Z4102,Z377,Z377⟩,⟨(R u57 Z1258 57),Z5017,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2084,(R (R Z6505 u89 89) u105 105),Z2084,Z2084⟩,⟨Z3121,(R Z7209 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z565,Z4276,Z565,Z565⟩,⟨(R (R Z1513 u85 85) u89 89),Z5155,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2307,(R (R Z6793 u82 82) u83 83),Z2307,Z2307⟩,⟨Z3384,(R Z7379 u105 105),Z3384,Z3384⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5308,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R Z6939 u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3613,(R Z7552 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3876,(R Z7776 u105 105),(R (R Z189 u66 66) u67 67)⟩,⟨Z1137,Z4797,Z1137,Z1137⟩,⟨Z1981,Z5827,Z1981,Z1981⟩,⟨Z2867,(R Z7118 u89 89),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,Z5063,Z1360,Z1360⟩,⟨(R u122 Z2179 122),(R Z6649 u105 105),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3189 122),(R Z7255 u123 123),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z612,Z4340,Z612,Z612⟩,⟨(R u96 Z1547 96),Z5188,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z6830 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3430,(R (R Z7421 u83 83) u123 123),Z3430,Z3430⟩⟩,⟨⟨Z768,Z4586,Z768,Z768⟩,⟨(R (R Z1791 u33 33) u51 51),Z5378,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R (R Z6985 u89 89) u105 105),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121)⟩,⟨Z3651,(R (R Z7598 u83 83) u105 105),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z258,Z3986,Z7808,Z258⟩,⟨Z1167,Z4909,Z1167,Z1167⟩,⟨Z2014,Z6014,Z2014,Z2014⟩,⟨(R u122 Z2984 122),Z7141,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z498,Z4186,Z498,Z498⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5086,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6727,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R Z3260 u123 123),(R (R Z7307 u82 82) u83 83),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z643 u9 9),Z4398,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1579 32),Z5230,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z6861 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R (R Z7472 u105 105) u123 123),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4674,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,Z5417,Z1846,Z1846⟩,⟨Z2663,(R Z7009 u105 105),Z2663,Z2663⟩,⟨Z3710,(R (R Z7628 u83 83) u123 123),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3810,(R (R Z7713 u89 89) u105 105),(R u1 Z42 1)⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨(R (R (R Z1894 u33 33) u38 38) u53 53),Z5658,(R (R (R Z1894 u33 33) u38 38) u53 53),(R (R (R Z1894 u33 33) u38 38) u53 53)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7057 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z335,Z4062,Z335,Z335⟩,⟨(R u96 Z1229 96),Z4948,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6269,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3077,(R Z7177 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z539,Z4236,Z539,Z539⟩,⟨(R u96 Z1457 96),Z5138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z6763,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7355 u105 105),Z3331,Z3331⟩⟩,⟨⟨Z680,Z4486,Z680,Z680⟩,⟨(R u32 Z1639 32),Z5287,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2456 48),(R Z6904 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3521,(R (R Z7532 u82 82) u105 105),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3858,(R Z7749 u105 105),Z152⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4770,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u102 Z1967 102),Z5746,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2833,(R Z7089 u82 82),Z2833,Z2833⟩⟩,⟨⟨Z382,Z4116,Z382,Z382⟩,⟨Z1307,Z5032,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6525 u89 89) u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3147,(R Z7221 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z588,Z4294,Z588,Z588⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨Z2314,(R Z6800 u82 82),Z2314,Z2314⟩,⟨Z3393,(R Z7393 u123 123),Z3393,Z3393⟩⟩,⟨⟨Z738,Z4546,Z738,Z738⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5333,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),(R Z6949 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,(R Z7560 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R Z7781 u105 105),(R u1 Z195 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4854,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1990,Z5842,Z1990,Z1990⟩,⟨Z2878,(R Z7122 u89 89),Z2878,Z2878⟩⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,⟨Z1373,Z5068,Z1373,Z1373⟩,⟨(R Z2184 u105 105),Z6686,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u122 Z3201 122),(R Z7263 u123 123),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5197,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6834 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,(R (R Z7437 u89 89) u105 105),Z3436,Z3436⟩⟩,⟨⟨Z772,Z4634,Z772,Z772⟩,⟨(R Z1814 u67 67),Z5393,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2628,(R (R Z6990 u89 89) u123 123),Z2628,Z2628⟩,⟨Z3661,(R Z7608 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4002,(R (R Z7821 u105 105) u123 123),(R Z272 u38 38)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4916,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2019,Z6035,Z2019,Z2019⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7147,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z507 u66 66),Z4196,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1418 32),Z5097,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2240 u123 123),(R Z6737 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7314 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z648,Z4414,Z648,Z648⟩,⟨(R u96 Z1599 96),Z5250,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R (R Z6867 u105 105) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4688,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1852,Z5488,Z1852,Z1852⟩,⟨Z2673,(R Z7018 u105 105),Z2673,Z2673⟩,⟨Z3719,(R (R Z7690 u89 89) u105 105),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7697 u89 89),(R u1 Z4 1)⟩,⟨Z942,Z4706,Z942,Z942⟩,⟨Z1859,Z5547,Z1859,Z1859⟩,⟨(R Z2678 u114 114),Z7027,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4030,(R Z7838 u123 123),(R (R Z294 u66 66) u69 69)⟩,⟨Z1201,Z4926,Z1201,Z1201⟩,⟨Z2024,(R Z6118 u83 83),Z2024,Z2024⟩,⟨(R u57 Z3000 57),(R Z7154 u105 105),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z517,Z4206,Z517,Z517⟩,⟨(R u32 Z1430 32),Z5109,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z6744,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7326 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z663,Z4438,Z663,Z663⟩,⟨(R u96 Z1604 96),Z5261,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z6886,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,(R (R (R Z7499 u82 82) u83 83) u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R (R Z7721 u89 89) u123 123),(R u1 Z90 1)⟩,⟨Z1034,Z4749,Z1034,Z1034⟩,⟨(R u102 Z1951 102),Z5687,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2807,(R Z7066 u123 123),Z2807,Z2807⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4074,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1241 96),Z4994,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z6346,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3103 u123 123),(R Z7186 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z550,Z4250,Z550,Z550⟩,⟨(R u21 Z1480 21),Z5146,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2286 112),Z6770,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,Z7366,Z3351,Z3351⟩⟩,⟨⟨Z702,Z4502,Z702,Z702⟩,⟨(R u96 Z1645 96),Z5296,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R Z6915 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3560,(R (R Z7539 u82 82) u105 105),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z164,Z3863,(R Z7764 u123 123),Z164⟩,⟨(R u21 Z1099 21),Z4778,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u102 Z1972 102),Z5770,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2839 u117 117),(R Z7097 u83 83),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z391,Z4130,Z391,Z391⟩,⟨Z1328,Z5052,Z1328,Z1328⟩,⟨(R Z2157 u58 58),(R Z6573 u105 105),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7240 u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z595,Z4314,Z595,Z595⟩,⟨(R u32 Z1530 32),Z5178,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,(R Z6808 u83 83),Z2331,Z2331⟩,⟨Z3412,(R Z7406 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z749,Z4566,Z749,Z749⟩,⟨(R (R (R Z1737 u33 33) u38 38) u50 50),Z5357,(R (R (R Z1737 u33 33) u38 38) u50 50),(R (R (R Z1737 u33 33) u38 38) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3633,(R (R Z7582 u83 83) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3885,(R Z7792 u123 123),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1151 21),Z4864,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2001,Z5862,Z2001,Z2001⟩,⟨Z2892,(R Z7130 u105 105),Z2892,Z2892⟩⟩,⟨⟨(R Z483 u9 9),Z4170,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1380,Z5076,Z1380,Z1380⟩,⟨Z2205,Z6714,Z2205,Z2205⟩,⟨Z3233,(R (R Z7276 u105 105) u123 123),Z3233,Z3233⟩⟩,⟨⟨Z628,Z4370,Z628,Z628⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6843,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3451,(R Z7446 u105 105),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4650,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1820,Z5401,Z1820,Z1820⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6999 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3680,(R (R (R Z7616 u83 83) u105 105) u123 123),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3762,(R Z7701 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z960 u17 17) u51 51),Z4718,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1865,Z5566,Z1865,Z1865⟩,⟨(R (R Z2756 u50 50) u53 53),Z7044,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4044,Z310,Z310⟩,⟨(R u32 Z1210 32),Z4931,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z6153,Z2028,Z2028⟩,⟨Z3009,(R Z7161 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z529,Z4216,Z529,Z529⟩,⟨(R u96 Z1444 96),Z5128,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z6750 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,(R Z7345 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R Z669 u69 69),Z4454,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1608 96),Z5266,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6892,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,(R (R Z7516 u82 82) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R (R Z7732 u89 89) u123 123),(R u1 Z100 1)⟩,⟨(R (R Z1038 u82 82) u83 83),Z4758,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u102 Z1956 102),Z5704,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2819,Z7078,Z2819,Z2819⟩⟩,⟨⟨Z354,Z4090,Z354,Z354⟩,⟨(R u96 Z1247 96),Z5013,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),(R Z6397 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3109,(R (R Z7204 u82 82) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z562 u67 67),Z4266,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1489,Z5151,Z1489,Z1489⟩,⟨Z2302,(R Z6777 u123 123),Z2302,Z2302⟩,⟨Z3375,(R Z7375 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z720,Z4522,Z720,Z720⟩,⟨(R u96 Z1650 96),Z5304,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R Z6930 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3575,(R (R Z7548 u82 82) u105 105),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z186,Z3873,Z7772,Z186⟩,⟨(R u21 Z1104 21),Z4791,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u102 Z1976 102),Z5784,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2864,(R Z7101 u83 83),Z2864,Z2864⟩⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,⟨(R u122 Z1349 122),Z5060,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u122 Z2176 122),(R Z6629 u105 105),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3181 u58 58),(R (R Z7246 u89 89) u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z605,Z4330,Z605,Z605⟩,⟨(R u32 Z1534 32),Z5184,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R (R Z6816 u83 83) u123 123),Z2341,Z2341⟩,⟨Z3425,(R Z7414 u83 83),Z3425,Z3425⟩⟩,⟨⟨Z764,Z4578,Z764,Z764⟩,⟨Z1770,Z5368,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z6982 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,(R Z7591 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3978,(R (R Z7801 u105 105) u123 123),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1161 21),Z4892,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2009,Z5951,Z2009,Z2009⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7137,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z489,Z4178,Z489,Z489⟩,⟨(R (R Z1407 u83 83) u89 89),Z5081,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2214,Z6721,Z2214,Z2214⟩,⟨Z3251,(R Z7296 u89 89),Z3251,Z3251⟩⟩,⟨⟨Z638,Z4390,Z638,Z638⟩,⟨(R u32 Z1576 32),Z5217,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6854 u123 123),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3456,Z7460,Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4662,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,Z5407,Z1834,Z1834⟩,⟨Z2659,Z7004,Z2659,Z2659⟩,⟨Z3706,(R (R Z7621 u83 83) u123 123),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3794,(R Z7708 u89 89),(R u1 Z39 1)⟩,⟨Z991,Z4734,Z991,Z991⟩,⟨Z1869,Z5576,Z1869,Z1869⟩,⟨Z2775,Z7053,Z2775,Z2775⟩⟩,⟨⟨Z323,Z4054,Z323,Z323⟩,⟨(R u32 Z1218 32),Z4940,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6202,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z7172 u123 123),Z3018,Z3018⟩⟩,⟨⟨(R Z534 u9 9),Z4230,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1451 96),Z5133,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z6758,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3326,(R Z7349 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z677,Z4470,Z677,Z677⟩,⟨(R u32 Z1633 32),Z5271,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),Z6897,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3515,(R (R Z7521 u82 82) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R Z7741 u105 105),(R u1 Z104 1)⟩,⟨(R u21 Z1044 21),Z4764,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u102 Z1960 102),Z5743,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2823,(R Z7086 u82 82),Z2823,Z2823⟩⟩,⟨⟨Z378,Z4106,Z378,Z378⟩,⟨(R u57 Z1261 57),Z5019,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u57 Z2086 57),(R (R Z6506 u89 89) u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3134,(R Z7210 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z567,Z4282,Z567,Z567⟩,⟨(R (R Z1514 u85 85) u89 89),Z5156,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2310,(R (R Z6795 u82 82) u89 89),Z2310,Z2310⟩,⟨Z3385,(R (R Z7381 u105 105) u123 123),Z3385,Z3385⟩⟩,⟨⟨Z735,Z4536,Z735,Z735⟩,⟨(R u96 Z1658 96),Z5309,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6941,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3614,(R Z7553 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3877,(R Z7777 u105 105),(R (R Z190 u66 66) u67 67)⟩,⟨Z1141,Z4816,Z1141,Z1141⟩,⟨Z1984,Z5833,Z1984,Z1984⟩,⟨Z2870,(R Z7119 u89 89),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1362,Z5065,Z1362,Z1362⟩,⟨Z2180,(R Z6650 u105 105),Z2180,Z2180⟩,⟨(R u122 Z3190 122),Z7257,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z614,Z4342,Z614,Z614⟩,⟨(R u96 Z1548 96),Z5189,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R Z6831 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R Z7422 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z769,Z4624,Z769,Z769⟩,⟨Z1796,Z5380,Z1796,Z1796⟩,⟨(R u113 Z2602 113),(R Z6986 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3656,(R Z7601 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z259,Z3990,(R Z7813 u123 123),Z259⟩,⟨Z1173,Z4910,Z1173,Z1173⟩,⟨Z2015,(R Z6022 u123 123),Z2015,Z2015⟩,⟨(R u122 Z2985 122),(R Z7143 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z501,Z4190,Z501,Z501⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5087,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R Z2237 u105 105),(R Z6729 u123 123),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3261,(R (R Z7309 u82 82) u89 89),Z3261,Z3261⟩⟩,⟨⟨(R Z644 u9 9),Z4402,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1580 32),Z5236,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z6863 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,(R Z7473 u105 105),Z3463,Z3463⟩⟩,⟨⟨Z894,Z4678,Z894,Z894⟩,⟨Z1847,Z5429,Z1847,Z1847⟩,⟨Z2664,Z7012,Z2664,Z2664⟩,⟨Z3713,(R Z7629 u83 83),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3813,(R (R Z7714 u89 89) u105 105),(R u1 Z43 1)⟩,⟨Z1001,Z4741,Z1001,Z1001⟩,⟨(R (R (R Z1896 u33 33) u38 38) u53 53),Z5666,(R (R (R Z1896 u33 33) u38 38) u53 53),(R (R (R Z1896 u33 33) u38 38) u53 53)⟩,⟨Z2787,Z7059,Z2787,Z2787⟩⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,⟨(R u96 Z1232 96),Z4950,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),(R Z6285 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3078 u58 58),Z7179,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z541,Z4238,Z541,Z541⟩,⟨(R u96 Z1458 96),Z5141,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z6764,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,Z7358,Z3333,Z3333⟩⟩,⟨⟨Z692,Z4490,Z692,Z692⟩,⟨(R u32 Z1640 32),Z5291,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),(R Z6906 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,(R Z7533 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3859,(R Z7750 u105 105),Z158⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4771,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u102 Z1968 102),Z5761,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2834 u117 117),(R Z7090 u82 82),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z383,Z4118,Z383,Z383⟩,⟨Z1309,Z5036,Z1309,Z1309⟩,⟨Z2136,(R (R Z6526 u89 89) u123 123),Z2136,Z2136⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7223 u83 83),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z590,Z4298,Z590,Z590⟩,⟨(R u32 Z1520 32),Z5172,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,(R Z6802 u82 82),Z2315,Z2315⟩,⟨Z3394,(R Z7397 u123 123),Z3394,Z3394⟩⟩,⟨⟨Z739,Z4550,Z739,Z739⟩,⟨Z1712,Z5338,Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R Z6950 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3618,(R (R Z7562 u82 82) u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,Z7782,(R u1 Z199 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4860,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1993,Z5848,Z1993,Z1993⟩,⟨Z2879,(R Z7123 u89 89),Z2879,Z2879⟩⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,⟨Z1374,Z5069,Z1374,Z1374⟩,⟨Z2189,(R Z6693 u123 123),Z2189,Z2189⟩,⟨Z3208,(R Z7265 u105 105),Z3208,Z3208⟩⟩,⟨⟨Z621,Z4354,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5198,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z6835 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z7439 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z773,Z4638,Z773,Z773⟩,⟨(R Z1815 u67 67),Z5395,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2645,(R Z6991 u89 89),Z2645,Z2645⟩,⟨Z3663,(R (R Z7610 u83 83) u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z287,Z4006,(R Z7823 u105 105),Z287⟩,⟨(R (R Z1197 u83 83) u85 85),Z4921,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2020,(R Z6045 u82 82),Z2020,Z2020⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7148,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z509 u66 66),Z4198,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1419 32),Z5100,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2241 u105 105) u123 123),Z6739,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7318 u82 82) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z650,Z4418,Z650,Z650⟩,⟨(R u96 Z1600 96),Z5251,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),Z6869,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R (R Z7491 u82 82) u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4690,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1853,Z5525,Z1853,Z1853⟩,⟨Z2674,(R (R Z7020 u105 105) u123 123),Z2674,Z2674⟩,⟨Z3733,(R Z7691 u89 89),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3759,(R (R Z7698 u89 89) u105 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z944,Z4710,Z944,Z944⟩,⟨Z1860,Z5549,Z1860,Z1860⟩,⟨Z2734,(R Z7029 u123 123),Z2734,Z2734⟩⟩,⟨⟨Z300,Z4034,(R Z7844 u123 123),Z300⟩,⟨(R u32 Z1203 32),Z4927,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z6134,Z2025,Z2025⟩,⟨(R u57 Z3002 57),(R (R Z7156 u105 105) u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z518,Z4210,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5110,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),(R Z6746 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7330 u83 83) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z665 u69 69),Z4442,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1605 96),Z5263,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R Z6887 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R (R Z7512 u82 82) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R Z7725 u89 89) u123 123),(R u1 Z91 1)⟩,⟨Z1035,Z4751,Z1035,Z1035⟩,⟨(R u102 Z1953 102),Z5691,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7071 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z4078,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1242 96),Z5000,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R (R Z6357 u82 82) u89 89),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨Z3105,(R Z7191 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z557,Z4254,Z557,Z557⟩,⟨(R u21 Z1483 21),Z5147,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2287 112),Z6771,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3357,(R Z7368 u123 123),Z3357,Z3357⟩⟩,⟨⟨Z704,Z4506,Z704,Z704⟩,⟨(R u96 Z1646 96),Z5301,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z6921 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,(R Z7542 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z165,Z3864,(R Z7769 u105 105),Z165⟩,⟨(R u21 Z1100 21),Z4779,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u102 Z1973 102),Z5772,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2840,(R Z7098 u83 83),Z2840,Z2840⟩⟩,⟨⟨Z398,Z4134,Z398,Z398⟩,⟨(R Z1329 u58 58),Z5057,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R Z2159 u58 58),(R Z6575 u105 105),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3158,(R (R Z7241 u89 89) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z599,Z4318,Z599,Z599⟩,⟨(R u32 Z1531 32),Z5179,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R Z6809 u83 83),Z2335,Z2335⟩,⟨Z3417,(R (R Z7409 u82 82) u123 123),Z3417,Z3417⟩⟩,⟨⟨Z761,Z4568,Z761,Z761⟩,⟨(R u102 Z1749 102),Z5359,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u112 Z2481 112),(R (R Z6964 u83 83) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,(R (R Z7583 u83 83) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3886,(R Z7796 u123 123),(R u1 Z207 1)⟩,⟨Z1155,Z4866,Z1155,Z1155⟩,⟨Z2002,Z5871,Z2002,Z2002⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7131,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z484 u9 9),Z4172,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1382,Z5077,Z1382,Z1382⟩,⟨Z2209,(R Z6717 u82 82),Z2209,Z2209⟩,⟨Z3234,Z7279,Z3234,Z3234⟩⟩,⟨⟨Z632,Z4374,Z632,Z632⟩,⟨(R u32 Z1573 32),Z5204,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6844,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7453,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4652,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1821,Z5402,Z1821,Z1821⟩,⟨(R (R Z2650 u50 50) u51 51),Z7001,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3684,(R (R Z7617 u83 83) u105 105),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7703 u89 89) u123 123),(R u1 Z36 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4726,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1866,Z5570,Z1866,Z1866⟩,⟨(R (R (R Z2757 u38 38) u50 50) u53 53),Z7045,(R (R (R Z2757 u38 38) u50 50) u53 53),(R (R (R Z2757 u38 38) u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4046,Z320,Z320⟩,⟨(R u32 Z1212 32),Z4932,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2029,(R Z6162 u123 123),Z2029,Z2029⟩,⟨(R u57 Z3011 57),Z7163,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z530,Z4222,Z530,Z530⟩,⟨(R u96 Z1445 96),Z5130,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R Z6751 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,(R (R Z7346 u89 89) u105 105),Z3322,Z3322⟩⟩,⟨⟨(R Z670 u69 69),Z4458,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1629 32),Z5267,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z6893,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3503,(R (R Z7517 u82 82) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R Z7734 u105 105),(R u1 Z101 1)⟩,⟨(R (R Z1039 u82 82) u83 83),Z4760,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u102 Z1957 102),Z5712,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2820,(R Z7080 u123 123),Z2820,Z2820⟩⟩,⟨⟨Z366,Z4094,Z366,Z366⟩,⟨Z1250,Z5014,Z1250,Z1250⟩,⟨(R u112 Z2074 112),(R (R Z6405 u83 83) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3115,(R Z7205 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z4270,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1502,Z5152,Z1502,Z1502⟩,⟨Z2304,Z6778,Z2304,Z2304⟩,⟨Z3378,(R Z7377 u105 105),Z3378,Z3378⟩⟩,⟨⟨Z721,Z4526,Z721,Z721⟩,⟨(R u96 Z1652 96),Z5305,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R Z6932 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3579,(R (R (R Z7550 u82 82) u105 105) u123 123),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z3874,(R Z7774 u123 123),Z187⟩,⟨(R u21 Z1105 21),Z4793,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1977,Z5819,Z1977,Z1977⟩,⟨Z2865,(R Z7103 u83 83),Z2865,Z2865⟩⟩,⟨⟨Z405,Z4144,Z405,Z405⟩,⟨(R u122 Z1352 122),Z5061,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2177,(R (R Z6646 u105 105) u123 123),Z2177,Z2177⟩,⟨Z3182,(R Z7250 u105 105),Z3182,Z3182⟩⟩,⟨⟨Z606,Z4332,Z606,Z606⟩,⟨(R u32 Z1535 32),Z5185,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2343 u105 105),(R Z6817 u83 83),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3427,(R Z7415 u83 83),Z3427,Z3427⟩⟩,⟨⟨Z765,Z4582,Z765,Z765⟩,⟨(R (R Z1788 u33 33) u51 51),Z5374,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z6983 u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R Z7593 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,Z3982,Z7804,Z247⟩,⟨(R u21 Z1164 21),Z4899,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2010,Z5955,Z2010,Z2010⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7138 u105 105),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z491,Z4182,Z491,Z491⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5082,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2224,(R Z6724 u105 105),Z2224,Z2224⟩,⟨Z3252,(R Z7300 u105 105),Z3252,Z3252⟩⟩,⟨⟨(R Z639 u9 9),Z4392,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1577 32),Z5224,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R Z6856 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3458,(R Z7466 u123 123),Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4666,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,Z5413,Z1843,Z1843⟩,⟨Z2660,Z7005,Z2660,Z2660⟩,⟨Z3707,(R Z7623 u83 83),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3799,(R (R Z7710 u89 89) u123 123),(R u1 Z40 1)⟩,⟨Z992,Z4736,Z992,Z992⟩,⟨Z1870,Z5582,Z1870,Z1870⟩,⟨(R u102 Z2776 102),(R Z7054 u82 82),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z326,Z4056,Z326,Z326⟩,⟨(R u32 Z1219 32),Z4945,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z6230,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7174 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R Z536 u9 9),Z4232,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1452 96),Z5134,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z6759,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3327,(R (R Z7351 u89 89) u123 123),Z3327,Z3327⟩⟩,⟨⟨Z678,Z4474,Z678,Z678⟩,⟨(R u32 Z1636 32),Z5272,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R Z6899 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3517,(R Z7525 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R Z7746 u123 123),Z141⟩,⟨(R u21 Z1045 21),Z4768,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u102 Z1963 102),Z5744,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2830,(R Z7087 u82 82),Z2830,Z2830⟩⟩,⟨⟨Z379,Z4110,Z379,Z379⟩,⟨(R u57 Z1267 57),Z5029,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u57 Z2089 57),(R (R Z6507 u89 89) u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3135,(R Z7211 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z586,Z4286,Z586,Z586⟩,⟨(R (R Z1517 u85 85) u89 89),Z5166,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2312,(R Z6796 u82 82),Z2312,Z2312⟩,⟨Z3388,(R Z7386 u123 123),Z3388,Z3388⟩⟩,⟨⟨Z736,Z4538,Z736,Z736⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5328,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2472 112),Z6945,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3615,(R (R Z7555 u82 82) u123 123),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3878,(R Z7778 u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4824,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1988,Z5839,Z1988,Z1988⟩,⟨Z2872,(R Z7120 u89 89),Z2872,Z2872⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4152,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1368,Z5066,Z1368,Z1368⟩,⟨(R u122 Z2181 122),(R Z6665 u123 123),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3191 122),(R Z7258 u105 105),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z616,Z4346,Z616,Z616⟩,⟨(R u96 Z1549 96),Z5194,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),(R (R Z6832 u89 89) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7434 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z770,Z4626,Z770,Z770⟩,⟨Z1797,Z5390,Z1797,Z1797⟩,⟨(R u113 Z2604 113),(R Z6987 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3658,(R (R Z7603 u83 83) u123 123),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z261,Z3994,(R Z7818 u105 105),Z261⟩,⟨Z1184,Z4914,Z1184,Z1184⟩,⟨Z2016,Z6026,Z2016,Z2016⟩,⟨(R u122 Z2988 122),(R Z7145 u105 105),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z504,Z4192,Z504,Z504⟩,⟨Z1413,Z5088,Z1413,Z1413⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z6734 u82 82),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨(R Z3262 u123 123),(R Z7311 u82 82),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨(R u32 Z1581 32),Z5242,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R Z6864 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,Z7482,Z3464,Z3464⟩⟩,⟨⟨Z895,Z4682,Z895,Z895⟩,⟨Z1848,Z5432,Z1848,Z1848⟩,⟨Z2671,(R Z7016 u105 105),Z2671,Z2671⟩,⟨Z3715,(R Z7688 u89 89),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3816,(R (R (R Z7716 u89 89) u105 105) u123 123),(R u1 Z44 1)⟩,⟨Z1005,Z4743,Z1005,Z1005⟩,⟨(R (R Z1897 u33 33) u53 53),Z5680,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2795,Z7060,Z2795,Z2795⟩⟩,⟨⟨Z346,Z4066,Z346,Z346⟩,⟨(R u96 Z1235 96),Z4960,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z6293 u82 82),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R u122 Z3092 122),(R Z7181 u105 105),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z544,Z4242,Z544,Z544⟩,⟨Z1463,Z5143,Z1463,Z1463⟩,⟨(R u112 Z2280 112),(R Z6765 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7360 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z694,Z4492,Z694,Z694⟩,⟨(R u32 Z1642 32),Z5292,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z6910 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,(R Z7534 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R (R Z7752 u105 105) u123 123),Z159⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4773,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u102 Z1969 102),Z5764,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2835 u117 117),(R Z7091 u82 82),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z385,Z4122,Z385,Z385⟩,⟨Z1312,Z5038,Z1312,Z1312⟩,⟨Z2140,(R (R Z6528 u89 89) u123 123),Z2140,Z2140⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7225 u83 83) u123 123),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z591,Z4302,Z591,Z591⟩,⟨(R u32 Z1521 32),Z5173,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2316,(R (R Z6804 u82 82) u123 123),Z2316,Z2316⟩,⟨Z3395,(R Z7401 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z740,Z4558,Z740,Z740⟩,⟨Z1727,Z5339,Z1727,Z1727⟩,⟨(R u112 Z2476 112),(R (R Z6952 u82 82) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3619,(R (R Z7578 u83 83) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3882,Z7783,(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1147 u82 82),Z4861,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1996,Z5849,Z1996,Z1996⟩,⟨Z2887,(R Z7124 u89 89),Z2887,Z2887⟩⟩,⟨⟨Z475,Z4164,Z475,Z475⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨Z2197,Z6698,Z2197,Z2197⟩,⟨Z3211,(R Z7270 u123 123),Z3211,Z3211⟩⟩,⟨⟨Z622,Z4358,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5200,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,(R Z7440 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z774,Z4642,Z774,Z774⟩,⟨(R Z1817 u67 67),Z5396,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2646,(R Z6994 u105 105),Z2646,Z2646⟩,⟨Z3665,(R Z7611 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4010,(R (R Z7825 u105 105) u123 123),(R u102 Z288 102)⟩,⟨(R Z1198 u85 85),Z4922,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2021,Z6062,Z2021,Z2021⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7150 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z510 u66 66),Z4200,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1420 32),Z5104,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R Z6741 u105 105),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7321 u83 83) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z651,Z4422,Z651,Z651⟩,⟨(R u96 Z1601 96),Z5256,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),Z6870,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3489,Z3489⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4694,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R Z2675 u114 114),Z7022,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3735,(R Z7692 u89 89),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7699 u89 89),(R u65 Z31 65)⟩,⟨Z953,Z4714,Z953,Z953⟩,⟨Z1863,Z5564,Z1863,Z1863⟩,⟨Z2749,(R Z7032 u123 123),Z2749,Z2749⟩⟩,⟨⟨Z308,Z4038,Z308,Z308⟩,⟨(R u32 Z1206 32),Z4929,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2026,(R Z6142 u105 105),Z2026,Z2026⟩,⟨Z3005,Z7158,Z3005,Z3005⟩⟩,⟨⟨Z519,Z4212,Z519,Z519⟩,⟨(R u32 Z1432 32),Z5116,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6748,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3317,(R Z7343 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z666 u69 69),Z4446,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),Z5264,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R Z6890 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3498,(R (R Z7513 u82 82) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R Z7726 u89 89),(R u1 Z92 1)⟩,⟨(R (R Z1036 u82 82) u83 83),Z4752,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u102 Z1954 102),Z5692,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7075 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4080,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1244 96),Z5001,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z6361 u82 82),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u57 Z3106 57),(R Z7195 u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4258,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u21 Z1484 21),Z5149,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2292,(R Z6772 u105 105),Z2292,Z2292⟩,⟨Z3359,(R Z7370 u105 105),Z3359,Z3359⟩⟩,⟨⟨Z718,Z4510,Z718,Z718⟩,⟨(R u96 Z1648 96),Z5302,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),Z6922,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3566,(R Z7545 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z184,Z3866,Z7770,Z184⟩,⟨(R u21 Z1101 21),Z4782,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u102 Z1974 102),Z5775,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2841,(R Z7099 u83 83),Z2841,Z2841⟩⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,⟨(R Z1330 u58 58),Z5058,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z2161 u58 58),Z6577,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3179 u58 58),(R Z7242 u89 89),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z600,Z4322,Z600,Z600⟩,⟨(R u32 Z1532 32),Z5181,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R Z6812 u83 83),Z2336,Z2336⟩,⟨Z3420,(R Z7410 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z762,Z4570,Z762,Z762⟩,⟨(R (R Z1762 u66 66) u114 114),Z5361,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2483 112),(R Z6965 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3641,(R (R Z7584 u83 83) u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3974,(R Z7797 u105 105),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1159 21),Z4881,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2004,Z5883,Z2004,Z2004⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7133,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z486,Z4174,Z486,Z486⟩,⟨Z1383,Z5078,Z1383,Z1383⟩,⟨Z2211,(R Z6718 u83 83),Z2211,Z2211⟩,⟨Z3235,(R Z7288 u123 123),Z3235,Z3235⟩⟩,⟨⟨Z633,Z4378,Z633,Z633⟩,⟨(R u32 Z1574 32),Z5206,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z6849 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R Z7454 u105 105),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4654,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z5404,Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7002 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3686,(R Z7618 u83 83),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R (R Z7705 u89 89) u105 105),(R u1 Z37 1)⟩,⟨Z989,Z4730,Z989,Z989⟩,⟨Z1867,Z5571,Z1867,Z1867⟩,⟨(R (R (R Z2759 u38 38) u50 50) u53 53),(R Z7046 u105 105),(R (R (R Z2759 u38 38) u50 50) u53 53),(R (R (R Z2759 u38 38) u50 50) u53 53)⟩⟩,⟨⟨Z321,Z4050,Z321,Z321⟩,⟨(R u32 Z1215 32),Z4935,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6189 u89 89),Z2030,Z2030⟩,⟨(R u57 Z3012 57),(R Z7165 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z531,Z4226,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5131,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6753 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3323,(R Z7347 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u32 Z1630 32),Z5269,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2433 112),(R Z6894 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,(R (R Z7518 u82 82) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,Z7737,(R u1 Z102 1)⟩,⟨(R Z1040 u83 83),Z4762,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u102 Z1958 102),Z5727,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2821,(R (R Z7082 u82 82) u83 83),Z2821,Z2821⟩⟩,⟨⟨Z375,Z4098,Z375,Z375⟩,⟨Z1255,Z5015,Z1255,Z1255⟩,⟨(R u112 Z2076 112),(R (R Z6441 u83 83) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3118 57),(R (R Z7208 u82 82) u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4274,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1508,Z5153,Z1508,Z1508⟩,⟨Z2305,Z6787,Z2305,Z2305⟩,⟨Z3380,(R Z7378 u105 105),Z3380,Z3380⟩⟩,⟨⟨Z723,Z4530,Z723,Z723⟩,⟨(R u96 Z1653 96),Z5306,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2468 48),(R Z6935 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3591,(R (R Z7551 u82 82) u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3875,Z7775,(R (R Z188 u66 66) u67 67)⟩,⟨Z1114,Z4795,Z1114,Z1114⟩,⟨Z1978,Z5826,Z1978,Z1978⟩,⟨Z2866,(R (R Z7105 u83 83) u123 123),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5062,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u122 Z2178 122),(R (R Z6648 u105 105) u123 123),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3184 u58 58),Z7253,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z611,Z4338,Z611,Z611⟩,⟨(R u96 Z1546 96),Z5186,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R Z6829 u89 89),Z2348,Z2348⟩,⟨Z3428,(R (R Z7416 u83 83) u105 105),Z3428,Z3428⟩⟩,⟨⟨Z767,Z4584,Z767,Z767⟩,⟨(R (R Z1789 u33 33) u51 51),Z5376,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2514 113),(R Z6984 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R (R Z7595 u83 83) u123 123),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z250,Z3984,(R Z7806 u123 123),Z250⟩,⟨Z1166,Z4904,Z1166,Z1166⟩,⟨Z2013,Z5963,Z2013,Z2013⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7140,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z497,Z4184,Z497,Z497⟩,⟨(R (R Z1409 u89 89) u123 123),Z5083,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2233,Z6725,Z2233,Z2233⟩,⟨Z3253,(R Z7305 u123 123),Z3253,Z3253⟩⟩,⟨⟨(R Z640 u9 9),Z4394,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1578 32),Z5225,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,Z6858,Z2401,Z2401⟩,⟨Z3460,(R Z7468 u105 105),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4668,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,Z5414,Z1845,Z1845⟩,⟨Z2662,(R Z7007 u123 123),Z2662,Z2662⟩,⟨Z3708,(R (R Z7625 u83 83) u123 123),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3800,(R (R Z7712 u89 89) u105 105),(R u1 Z41 1)⟩,⟨Z993,Z4737,Z993,Z993⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R u102 Z2780 102),(R Z7055 u83 83),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,⟨(R u32 Z1221 32),Z4946,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R Z6237 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3075 u58 58),(R Z7175 u83 83),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z538 u9 9),Z4234,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1456 96),Z5137,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z6762 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,Z7353,Z3328,Z3328⟩⟩,⟨⟨Z679,Z4482,Z679,Z679⟩,⟨(R u32 Z1638 32),Z5273,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),(R Z6903 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3519,(R Z7527 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3854,(R Z7748 u105 105),Z146⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4769,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u102 Z1966 102),Z5745,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2831,(R (R Z7088 u82 82) u105 105),Z2831,Z2831⟩⟩,⟨⟨Z380,Z4114,Z380,Z380⟩,⟨(R (R Z1275 u9 9) u17 17),Z5030,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u57 Z2095 57),(R (R Z6508 u89 89) u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3141,(R (R Z7213 u82 82) u123 123),Z3141,Z3141⟩⟩,⟨⟨Z587,Z4290,Z587,Z587⟩,⟨(R (R Z1518 u85 85) u89 89),Z5167,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2313,(R Z6797 u82 82),Z2313,Z2313⟩,⟨Z3392,(R Z7390 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z737,Z4542,Z737,Z737⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5330,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3616,(R (R Z7559 u82 82) u123 123),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3879,(R (R Z7780 u105 105) u123 123),(R Z192 u67 67)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4847,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1989,Z5841,Z1989,Z1989⟩,⟨Z2876,(R (R Z7121 u89 89) u105 105),Z2876,Z2876⟩⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,⟨Z1371,Z5067,Z1371,Z1371⟩,⟨(R u122 Z2182 122),Z6670,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3193,Z7261,Z3193,Z3193⟩⟩,⟨⟨Z617,Z4348,Z617,Z617⟩,⟨(R u96 Z1556 96),Z5196,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z6833 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7435 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z771,Z4630,Z771,Z771⟩,⟨(R Z1813 u67 67),Z5391,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2613 113),(R Z6988 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3660,(R (R Z7605 u83 83) u105 105),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3998,(R Z7819 u105 105),(R Z270 u38 38)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4915,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2018,Z6034,Z2018,Z2018⟩,⟨(R u122 Z2991 122),Z7146,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z506 u66 66),Z4194,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1414 32),Z5091,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z6735 u83 83),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7313 u82 82) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z647,Z4410,Z647,Z647⟩,⟨(R u32 Z1582 32),Z5248,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R Z6865 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z7488 u123 123),Z3465,Z3465⟩⟩,⟨⟨Z900,Z4686,Z900,Z900⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨Z2672,(R Z7017 u105 105),Z2672,Z2672⟩,⟨Z3716,(R Z7689 u89 89),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3817,(R (R Z7717 u89 89) u105 105),(R u1 Z45 1)⟩,⟨Z1014,Z4744,Z1014,Z1014⟩,⟨(R u102 Z1899 102),Z5685,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2796,(R Z7061 u105 105),Z2796,Z2796⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4068,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z4971,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R Z6306 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3093 122),Z7182,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z545,Z4246,Z545,Z545⟩,⟨Z1466,Z5144,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z6766 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7363 u105 105),Z3337,Z3337⟩⟩,⟨⟨Z695,Z4494,Z695,Z695⟩,⟨(R u96 Z1643 96),Z5293,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2459 48),Z6911,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3542,(R Z7535 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z7757 u123 123),Z160⟩,⟨Z1095,Z4774,Z1095,Z1095⟩,⟨(R u102 Z1970 102),Z5766,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2836 u117 117),(R (R Z7093 u82 82) u123 123),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,⟨Z1315,Z5040,Z1315,Z1315⟩,⟨Z2145,Z6538,Z2145,Z2145⟩,⟨(R Z3154 u121 121),(R Z7238 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z593,Z4306,Z593,Z593⟩,⟨(R u32 Z1522 32),Z5174,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2318,(R Z6805 u82 82),Z2318,Z2318⟩,⟨Z3397,(R Z7403 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z747,Z4562,Z747,Z747⟩,⟨(R (R (R Z1735 u33 33) u38 38) u50 50),Z5353,(R (R (R Z1735 u33 33) u38 38) u50 50),(R (R (R Z1735 u33 33) u38 38) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6953 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3620,(R (R Z7579 u83 83) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R Z7785 u123 123),(R u1 Z201 1)⟩,⟨Z1148,Z4862,Z1148,Z1148⟩,⟨Z1997,Z5852,Z1997,Z1997⟩,⟨Z2890,(R (R Z7126 u89 89) u123 123),Z2890,Z2890⟩⟩,⟨⟨Z477,Z4166,Z477,Z477⟩,⟨Z1376,Z5071,Z1376,Z1376⟩,⟨Z2203,(R Z6710 u123 123),Z2203,Z2203⟩,⟨Z3222,(R Z7272 u105 105),Z3222,Z3222⟩⟩,⟨⟨Z626,Z4362,Z626,Z626⟩,⟨(R u96 Z1560 96),Z5201,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z6841 u105 105),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3445,(R (R Z7442 u89 89) u123 123),Z3445,Z3445⟩⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨Z2647,Z6995,Z2647,Z2647⟩,⟨Z3668,(R (R Z7613 u83 83) u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4018,(R (R Z7828 u105 105) u123 123),(R u102 Z289 102)⟩,⟨(R Z1199 u83 83),Z4923,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2022,Z6064,Z2022,Z2022⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7152 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z511 u66 66),Z4202,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1425 32),Z5107,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z6742,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7323 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z654,Z4426,Z654,Z654⟩,⟨(R u96 Z1602 96),Z5258,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6872 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,(R (R Z7495 u82 82) u83 83),Z3491,Z3491⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4698,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨(R Z2676 u114 114),Z7023,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3741,(R Z7693 u89 89),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34233 ok34233)
